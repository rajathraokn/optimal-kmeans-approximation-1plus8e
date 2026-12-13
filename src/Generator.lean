import ClockDrift
import FiniteComparison
import Mathlib.Tactic

/-! Exact bookkeeping for (17)–(24a) of the physical rounding argument.
For target i and source t, the internal indicator is edge i t.
External source h is recorded through ext i h. -/
namespace KMeansPhysicalGenerator
open scoped BigOperators
open KMeansFCI

noncomputable def integrate {ι : Type*} [Fintype ι] (m : ι → ℝ) (f : ι → ℝ) := avg m f

private theorem scale {ι : Type*} [Fintype ι] (m f : ι → ℝ) (k : ℝ) :
    integrate m (fun i => k*f i) = k*integrate m f := by
  simp only [integrate,avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem additive {ι : Type*} [Fintype ι] (m f h : ι → ℝ) :
    integrate m (fun i => f i+h i) = integrate m f+integrate m h := by
  simp [integrate,avg,mul_add,Finset.sum_add_distrib]

private theorem subtract {ι : Type*} [Fintype ι] (m f h : ι → ℝ) :
    integrate m (fun i => f i-h i) = integrate m f-integrate m h := by
  simp [integrate,avg,mul_sub,Finset.sum_sub_distrib]

private theorem constant {ι : Type*} [Fintype ι] (m : ι → ℝ) (k : ℝ) :
    integrate m (fun _ => k) = (∑ i, m i)*k := by simp [integrate,avg,Finset.sum_mul]

private theorem swap {ι j : Type*} [Fintype ι] [Fintype j] (m : ι → ℝ) (n : j → ℝ) (F : ι → j → ℝ) :
    integrate m (fun i => integrate n (F i)) = integrate n (fun t => integrate m (fun i => F i t)) := by
  simp only [integrate,avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem mono {ι : Type*} [Fintype ι] (m f h : ι → ℝ)
    (mpos : ∀ i, 0 ≤ m i) (bound : ∀ i, f i ≤ h i) : integrate m f ≤ integrate m h :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (mpos i)

/-- The generator (17) at a graph realization, with its external part
expanded into one linear target sum plus the mixed erased-mass/cost term. -/
noncomputable def atGraph {ι h : Type*} [Fintype ι] [Fintype h] (m c : ι → ℝ)
    (extMass bOut : h → ℝ) (edge : ι → ι → ℝ) (ext : ι → h → ℝ) (a B V f : ℝ) : ℝ :=
  integrate m (fun t => c t -
    integrate m (fun i => (1-edge i t)*max 0 (c t-a*c i)) - f) +
  integrate extMass (fun z =>
    (integrate m (fun i => ext i z)) * bOut z - a*integrate m (fun i => c i*ext i z)
    - B*(integrate m (fun i => ext i z))*(V-integrate m (fun i => c i*ext i z)))

/-- The expected external linear contributions can be transposed to targets. -/
private theorem external_linear {ι h : Type*} [Fintype ι] [Fintype h] (m c : ι → ℝ)
    (extMass bOut : h → ℝ) (ext : ι → h → ℝ) (a B V : ℝ) :
    integrate extMass (fun z => (integrate m (fun i => ext i z))*bOut z -
      a*integrate m (fun i => c i*ext i z) - B*V*integrate m (fun i => ext i z)) =
    integrate m (fun i => integrate extMass (fun z => ext i z*(bOut z-a*c i-B*V))) := by
  rw [← swap]
  congr 1; funext z
  have eq i : ext i z*(bOut z-a*c i-B*V) =
      bOut z*ext i z - a*(c i*ext i z) - (B*V)*ext i z := by ring
  simp_rw [eq]
  rw [subtract,subtract,scale,scale,scale]
  ring

/-- Each row's contribution to (17) from averaging a graph law. The only
nonlinear feature is the external mixed erasure moment M. -/
noncomputable def rowGenerator {ι h : Type*} [Fintype ι] [Fintype h] (m c : ι → ℝ)
    (extMass bOut : h → ℝ) (q : ι → ι → ℝ) (qext : ι → h → ℝ) (a B V f M : ℝ) : ℝ :=
  integrate m (fun t => c t - integrate m (fun i => (1-q i t)*max 0 (c t-a*c i)) - f) +
  integrate m (fun i => integrate extMass (fun z => qext i z*(bOut z-a*c i-B*V))) + B*M

/-- Linearity of expectation converts the full graph generator to its
marginals and its single second-order moment. The graph law can be compressed. -/
theorem mean_generator {ω ι h : Type*} [Fintype ω] [Fintype ι] [Fintype h]
    (p : ω → ℝ) (m c : ι → ℝ) (extMass bOut : h → ℝ)
    (edge : ω → ι → ι → ℝ) (ext : ω → ι → h → ℝ) (q : ι → ι → ℝ) (qext : ι → h → ℝ)
    (a B V f : ℝ) (hp : ∑ w, p w = 1)
    (inside : ∀ i t, integrate p (fun w => edge w i t) = q i t)
    (outside : ∀ i z, integrate p (fun w => ext w i z) = qext i z) :
    let M := integrate p (fun w => integrate extMass (fun z =>
      (integrate m (fun i => ext w i z))*(integrate m (fun i => c i*ext w i z))))
    integrate p (fun w => atGraph m c extMass bOut (edge w) (ext w) a B V f) =
      rowGenerator m c extMass bOut q qext a B V f M := by
  let mixed w := integrate extMass (fun z =>
    (integrate m (fun i => ext w i z))*(integrate m (fun i => c i*ext w i z)))
  let I w := integrate m (fun t => c t -
    integrate m (fun i => (1-edge w i t)*max 0 (c t-a*c i)) - f)
  let E w := integrate m (fun i => integrate extMass (fun z => ext w i z*(bOut z-a*c i-B*V)))
  have split w : atGraph m c extMass bOut (edge w) (ext w) a B V f =
      (I w + E w) + B*mixed w := by
    unfold atGraph; dsimp only [I,E,mixed]
    rw [← external_linear, ← scale, add_assoc, ← additive]
    congr 1; congr 1; funext z; ring
  dsimp only
  simp_rw [split]
  rw [additive,additive,scale]
  unfold rowGenerator
  have Ieq : integrate p I = integrate m (fun t => c t -
      integrate m (fun i => (1-q i t)*max 0 (c t-a*c i)) - f) := by
    dsimp only [I]
    rw [swap]
    congr 1; funext t
    rw [subtract,subtract,constant,constant,hp,one_mul,one_mul,swap]
    congr 2; congr 1; funext i
    have form w : (1-edge w i t)*max 0 (c t-a*c i) =
      max 0 (c t-a*c i)*(1-edge w i t) := by ring
    simp_rw [form]
    rw [scale,subtract,constant,hp,one_mul,inside]
    ring
  have Eeq : integrate p E =
      integrate m (fun i => integrate extMass (fun z => qext i z*(bOut z-a*c i-B*V))) := by
    dsimp only [E]
    rw [swap]
    congr 1; funext i; rw [swap]; congr 1; funext z
    have form w : ext w i z*(bOut z-a*c i-B*V) = (bOut z-a*c i-B*V)*ext w i z := by ring
    simp_rw [form]; rw [scale,outside]; ring
  rw [Ieq,Eeq]

/-- Cancellation of the clock coefficient in (24a), including the derivative
at the actual clock. -/
theorem generator_coefficient (x y : ℝ) (hx : 0 < x) :
    let a := KMeansClock.A x+KMeansClock.B x*(y-x)
    (1+y)*a+y*KMeansClock.B x+x*(y-x)*deriv KMeansClock.B x-1 =
      9*y+KMeansClock.B x*(y-x)^2 := by
  obtain ⟨h₁,h₂⟩ := KMeansClock.identities x hx
  dsimp only
  nlinarith only [h₁, congrArg (fun z : ℝ => (y-x)*z) h₂]

/-- Equation (24a) from the expected source generator, incoming marginal
mass, cap estimate (16), and mixed-moment bound. This form covers V=0 and
y=0 without dividing. The mass mᵢ of every internal copy equals g in the
physical execution. -/
theorem raw_drift {ι h : Type*} [Fintype ι] [Fintype h] (m c C w : ι → ℝ)
    (extMass bOut : h → ℝ) (q : ι → ι → ℝ) (qext : ι → h → ℝ) (K : ι → ι → ℝ)
    (x y V b g M : ℝ) (hx : 0 < x) (hm : ∀ i, 0 ≤ m i)
    (mass : ∑ i, m i = y) (total : integrate m c = V)
    (incoming : ∀ i, integrate extMass (qext i) = 1-w i)
    (cap : ∀ i, integrate extMass (fun z => qext i z*bOut z) ≤ (1-y)*b+(y-w i)*C i)
    (second : M ≤ integrate m (fun i => integrate m (fun j => K i j*c j))+g*V) :
    let B := KMeansClock.B x
    let a := KMeansClock.A x+B*(y-x)
    let f := a*V+(1-y)*b
    let drift := -x*(y-x)*deriv KMeansClock.B x*V + rowGenerator m c extMass bOut q qext a B V f M
    drift-B*g*V ≤ -(9*y+B*(y-x)^2)*V +
      integrate m (fun i => (y-w i)*C i+a*w i*c i+B*V*w i+
        B*integrate m (fun j => K i j*c j) -
        integrate m (fun j => (1-q i j)*max 0 (c j-a*c i))) := by
  let B := KMeansClock.B x
  let a := KMeansClock.A x+B*(y-x)
  let f := a*V+(1-y)*b
  let U i := (y-w i)*C i+a*w i*c i+B*V*w i
  let pen i := integrate m (fun j => (1-q i j)*max 0 (c j-a*c i))
  have hi : integrate m (fun t => c t -
      integrate m (fun i => (1-q i t)*max 0 (c t-a*c i)) - f) = V-integrate m pen-y*f := by
    rw [subtract,subtract,constant,mass,total,swap]
  have ext i : integrate extMass (fun z => qext i z*(bOut z-a*c i-B*V)) ≤
      ((1-y)*b + U i) - a*c i - B*V := by
    have form z : qext i z*(bOut z-a*c i-B*V) =
        qext i z*bOut z-(a*c i)*qext i z-(B*V)*qext i z := by ring
    simp_rw [form]
    rw [subtract,subtract,scale,scale,incoming]
    dsimp [U]; linarith only [cap i]
  have extbound := mono m _ _ hm ext
  rw [subtract,subtract,additive,constant,constant,scale,mass,total] at extbound
  have Bpos : 0 ≤ B := by
    obtain ⟨_,_,ls,_⟩ := KMeansClock.envelopes x hx.le
    dsimp [B,KMeansClock.B]; positivity
  have hK := mul_le_mul_of_nonneg_left second Bpos
  have coef := generator_coefficient x y hx
  change (1+y)*a+y*B+x*(y-x)*deriv KMeansClock.B x-1 = 9*y+B*(y-x)^2 at coef
  have pay := congrArg (fun z : ℝ => z*V) coef
  change -x*(y-x)*deriv KMeansClock.B x*V + rowGenerator m c extMass bOut q qext a B V f M - B*g*V ≤
        -(9*y+B*(y-x)^2)*V + integrate m (fun i => U i+B*integrate m (fun j => K i j*c j)-pen i)
  unfold rowGenerator; rw [hi,subtract,additive,scale]
  dsimp only [f] at *
  linarith only [extbound,hK,pay]

/-- Pointwise lower bound for the signed generator in the forced case of
(19). It uses the realized incoming mass and it remains valid at y=1. -/
theorem signed_generator {ι h : Type*} [Fintype ι] [Fintype h] (m c : ι → ℝ)
    (extMass bOut : h → ℝ) (edge : ι → ι → ℝ) (ext : ι → h → ℝ) (a B V f y : ℝ)
    (mpos : ∀ i, 0 ≤ m i) (cpos : ∀ i, 0 ≤ c i) (αpos : ∀ z, 0 ≤ extMass z)
    (bpos : ∀ z, 0 ≤ bOut z) (inside : ∀ i j, 0 ≤ edge i j ∧ edge i j ≤ 1)
    (outside : ∀ i z, 0 ≤ ext i z) (column : ∀ i, integrate extMass (ext i) ≤ 1)
    (mass : ∑ i, m i = y) (total : integrate m c = V) (hy : y ≤ 1)
    (ha : 0 ≤ a) (hB : 0 ≤ B) :
    -y*f-a*V-B*V*y ≤ atGraph m c extMass bOut edge ext a B V f := by
  let δ z := integrate m (fun i => ext i z)
  let Y z := integrate m (fun i => c i*ext i z)
  have Vpos : 0 ≤ V := total ▸ Finset.sum_nonneg fun i _ => mul_nonneg (mpos i) (cpos i)
  have δpos z : 0 ≤ δ z := Finset.sum_nonneg fun i _ => mul_nonneg (mpos i) (outside i z)
  have Ypos z : 0 ≤ Y z := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mpos i) (mul_nonneg (cpos i) (outside i z))
  have δmass : integrate extMass δ ≤ y := by
    dsimp only [δ]; rw [swap]
    exact (mono _ _ _ mpos column).trans (by rw [constant,mass,mul_one])
  have Ymass : integrate extMass Y ≤ V := by
    dsimp only [Y]; rw [swap,←total]
    apply mono _ _ _ mpos
    intro i; rw [scale]
    exact (mul_le_mul_of_nonneg_left (column i) (cpos i)).trans_eq (mul_one _)
  have internal t : -f ≤ c t - integrate m (fun i => (1-edge i t)*max 0 (c t-a*c i)) - f := by
    have row i : (1-edge i t)*max 0 (c t-a*c i) ≤ c t := by
      have maxle : max 0 (c t-a*c i) ≤ c t := max_le (cpos t) (by linarith only [mul_nonneg ha (cpos i)])
      calc
        _ ≤ 1 * max 0 (c t-a*c i) := mul_le_mul_of_nonneg_right
          (by linarith only [(inside i t).1]) (le_max_left _ _)
        _ ≤ _ := by simpa using maxle
    have h := mono _ _ _ mpos row
    rw [constant,mass] at h
    linarith only [h,mul_le_mul_of_nonneg_right hy (cpos t)]
  have I := mono _ _ _ mpos internal
  rw [constant,mass] at I
  have extrow z : (-a)*Y z + (-(B*V))*δ z ≤
      δ z*bOut z-a*Y z-B*δ z*(V-Y z) := by
    nlinarith only [mul_nonneg (δpos z) (bpos z),mul_nonneg (mul_nonneg hB (δpos z)) (Ypos z)]
  have E := mono _ _ _ αpos extrow
  rw [additive,scale,scale] at E
  change _ ≤ integrate m _ + integrate extMass (fun z => δ z*bOut z-a*Y z-B*δ z*(V-Y z))
  linarith only [I,E,mul_le_mul_of_nonneg_left Ymass ha,
    mul_le_mul_of_nonneg_left δmass (mul_nonneg hB Vpos)]

#print axioms mean_generator
#print axioms raw_drift
#print axioms signed_generator
end KMeansPhysicalGenerator
