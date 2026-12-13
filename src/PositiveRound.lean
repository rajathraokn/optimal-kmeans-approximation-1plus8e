import RadiusBounds
import Generator
import AveragedDrift

/-! Composition of the physical graph generator, radius rules, and pair
comparison for one positive-cost client state. -/
namespace KMeansPhysicalDrift
open scoped BigOperators
open KMeansSquared KMeansFCI KMeansPhysicalGenerator

/-- A metric state is written in units of a positive length σ=√(V/y).
The pair distance is already expressed in these units. All other distances
and caps inside `atGraph` are in physical units. -/
theorem positive_round {ω ι h : Type*} [Fintype ω] [Fintype ι] [Fintype h]
    (boxes : KMeansKernel.remaining) (p : ω → ℝ) (π d n s : ι → ℝ)
    (dist q : ι → ι → ℝ) (qout : ι → h → ℝ) (edge : ω → ι → ι → ℝ)
    (ext : ω → ι → h → ℝ) (extMass bOut : h → ℝ)
    (x y σ t ζ g b : ℝ)
    (hx : 0 < x) (hX : x ≤ 1) (hy : 0 < y) (hY : y ≤ 1) (_hσ : 0 < σ)
    (pLaw : ∑ w, p w = 1) (πpos : ∀ i, 0 ≤ π i) (πLaw : ∑ i, π i = 1)
    (dpos : ∀ i, 0 ≤ d i) (npos : ∀ i, 0 ≤ n i) (unit : avg π (fun i => (d i)^2) = 1)
    (srange : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (qrange : ∀ i j, 0 ≤ q i j ∧ q i j ≤ 1)
    (tpos : 0 ≤ t) (tbound : t ≤ 1/2) (zpos : 0 ≤ ζ) (zbound : ζ ≤ 1/2)
    (taper : |t-(21/25*KMeansClock.slope x)| ≤ ζ)
    (dnonneg : ∀ i j, 0 ≤ dist i j) (triangle : ∀ i j, dist i j ≤ d i+d j)
    (rule : ∀ i j, q i j < 1 → n i*(1-t*q i j) ≤ dist i j)
    (inside : ∀ i j, integrate p (fun w => edge w i j)=q i j)
    (outside : ∀ i z, integrate p (fun w => ext w i z)=qout i z)
    (mpos : ∀ z, 0 ≤ extMass z)
    (incoming : ∀ i, integrate extMass (qout i)=1-y*avg π (q i))
    (outSquare : ∀ i, integrate extMass (fun z => (qout i z)^2)=s i*(1-y*avg π (q i)))
    (cap : ∀ i, integrate extMass (fun z => qout i z*bOut z) ≤
      (1-y)*b+(y-y*avg π (q i))*capEnvelope (σ*d i) (σ*n i) t (s i))
    (second : let m := fun i => y*π i
              let c := fun i => (σ*d i)^2
              let K := fun i j => integrate extMass (fun z => qout i z*qout j z)
              integrate p (fun w => integrate extMass (fun z =>
                (integrate m (fun i => ext w i z))*(integrate m (fun i => c i*ext w i z)))) ≤
                integrate m (fun i => integrate m (fun j => K i j*c j))+g*(y*σ^2)) :
    let V := y*σ^2
    let B := KMeansClock.B x
    let a := KMeansClock.A x+B*(y-x)
    let f := a*V+(1-y)*b
    let generator := integrate p (fun w => atGraph (fun i => y*π i) (fun i => (σ*d i)^2)
      extMass bOut (edge w) (ext w) a B V f);
    -x*(y-x)*deriv KMeansClock.B x*V + generator ≤ B*g*V+153*ζ*V := by
  let V := y*σ^2
  let B := KMeansClock.B x
  let a := KMeansClock.A x+B*(y-x)
  let f := a*V+(1-y)*b
  let m i := y*π i
  let c i := (σ*d i)^2
  let w i := y*avg π (q i)
  let K i j := integrate extMass (fun z => qout i z*qout j z)
  let C i := capEnvelope (σ*d i) (σ*n i) t (s i)
  let gen := integrate p (fun z => atGraph m c extMass bOut (edge z) (ext z) a B V f)
  let M := integrate p (fun z => integrate extMass (fun h =>
    (integrate m (fun i => ext z i h))*(integrate m (fun i => c i*ext z i h))))
  have msum : ∑ i, m i = y := by dsimp [m]; rw [← Finset.mul_sum,πLaw,mul_one]
  have csum : integrate m c = V := by
    change (∑ i, y*π i*(σ*d i)^2) = y*σ^2
    calc
      _ = (y*σ^2) * ∑ i, π i*(d i)^2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by change (y*σ^2)*avg π (fun i => (d i)^2) = _; rw [unit,mul_one]
  have raw := raw_drift m c C w extMass bOut q qout K x y V b g M hx
    (fun i => mul_nonneg hy.le (πpos i)) msum csum incoming cap second
  have mean : gen = rowGenerator m c extMass bOut q qout a B V f M :=
    mean_generator p m c extMass bOut edge ext q qout a B V f pLaw inside outside
  let τ := 21/25*KMeansClock.slope x
  obtain ⟨_,_,ls,us⟩ := KMeansClock.envelopes x hx.le
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hτ' : τ ≤ 1/2 := by dsimp [τ]; linarith
  have geom i j (hh : q i j < 1) : ((1-2*ζ)*n i)*(1-τ*q i j) ≤ d i+d j := by
    have mult := mul_le_mul_of_nonneg_left
      (KMeansLocalLemmas.taper_factor ζ τ t (q i j) zpos hτ hτ' (qrange i j).1 (qrange i j).2 taper) (npos i)
    nlinarith only [mult,rule i j hh,triangle i j]
  have radius i : (1-avg π (q i))*(n i)^2 ≤ 8*((d i)^2+1) := by
    have twice j (hh : q i j < 1) := KMeansLocalLemmas.radius_twice (n i) (dist i j) t (q i j)
      (npos i) tbound (qrange i j).1 (qrange i j).2 (rule i j hh)
    have dc j : (dist i j)^2 ≤ 2*(d i)^2+2*(d j)^2 := by
      nlinarith only [pow_le_pow_left₀ (dnonneg i j) (triangle i j) 2,sq_nonneg (d i-d j)]
    have h := KMeansLocalLemmas.averaged_radius π (q i) (dist i) (fun j => (d j)^2)
      (n i) ((d i)^2) 1 πpos πLaw unit zero_lt_one (npos i) (dnonneg i)
      (fun j => (qrange i j).1) (fun j => (qrange i j).2) twice dc
    simpa [avg] using h
  have graph i j : 2*K i j ≤ s i*(1-w i)+s j*(1-w j) := by
    have cols := graph_from_external extMass qout (fun v => s v*(1-w v)) mpos outSquare i j
    simpa only [K,integrate,avg,mul_assoc] using cols
  let drift := -x*(y-x)*deriv KMeansClock.B x*V+gen
  have coefficient : B = 2*(4*KMeansClock.slope x) := by unfold B KMeansClock.B; ring
  have raw' : drift-B*g*V ≤ -(9*y+B*(y-x)^2)*V +
      sourceSum π d n s q K a (4*KMeansClock.slope x) y V σ t := by
    change -x*(y-x)*deriv KMeansClock.B x*V + gen - B*g*V ≤ _
    rw [mean]
    convert raw using 1
    dsimp only [sourceSum,integrate,avg,m,c,w,C]
    rw [← coefficient]
    simp only [B, a, mul_assoc]
  have h := drift_of_raw boxes π d n s q K x y V g σ t ζ drift hx.le hX hy hY rfl
    πpos πLaw dpos npos unit srange qrange tpos tbound zpos zbound taper geom radius graph
  rw [coefficient] at raw'
  have Aeq : a = 1+8*KMeansClock.value x+2*(4*KMeansClock.slope x)*(y-x) := by
    change KMeansClock.A x+B*(y-x) = _; rw [coefficient]; rfl
  rw [Aeq] at raw'
  exact h raw'

/-- If every live copy is at the client, the physical rule makes the cap
contribution vanish for each target, including the zero-radius convention. -/
theorem zero_cap {ι : Type*} [Fintype ι] (m q : ι → ℝ) (N t s y : ℝ)
    (mass : ∑ j, m j = y) (Npos : 0 ≤ N) (tbound : t ≤ 1/2)
    (range : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (colocated : ∀ j, q j < 1 → N*(1-t*q j) ≤ 0) :
    (y - integrate m q)*capEnvelope 0 N t s = 0 := by
  rcases Npos.eq_or_lt with he | hp
  · simp [← he,capEnvelope]
  · have full j : q j = 1 := by
      by_contra ne
      have hh := colocated j (lt_of_le_of_ne (range j).2 ne)
      have half : 0 < 1-t*q j := by
        nlinarith only [mul_le_mul_of_nonneg_right tbound (range j).1,(range j).2]
      exact (not_lt_of_ge hh) (mul_pos hp half)
    have allq : q = fun _ => 1 := funext full
    simp [allq,integrate,avg,mass]

/-- At V=0 the clock derivative vanishes and the expected score of (17)
is nonpositive, including the case of an empty comparison population. -/
theorem zero_round {ω ι h : Type*} [Fintype ω] [Fintype ι] [Fintype h]
    (p : ω → ℝ) (m N s : ι → ℝ) (q : ι → ι → ℝ) (qout : ι → h → ℝ)
    (edge : ω → ι → ι → ℝ) (ext : ω → ι → h → ℝ) (extMass bOut : h → ℝ)
    (x y t b : ℝ) (hx : 0 < x) (tbound : t ≤ 1/2) (pLaw : ∑ w, p w = 1)
    (mpos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = y) (Npos : ∀ i, 0 ≤ N i)
    (range : ∀ i j, 0 ≤ q i j ∧ q i j ≤ 1)
    (colocated : ∀ i j, q i j < 1 → N i*(1-t*q i j) ≤ 0)
    (inside : ∀ i j, integrate p (fun z => edge z i j)=q i j)
    (outside : ∀ i z, integrate p (fun o => ext o i z)=qout i z)
    (incoming : ∀ i, integrate extMass (qout i) = 1-integrate m (q i))
    (cap : ∀ i, integrate extMass (fun z => qout i z*bOut z) ≤
      (1-y)*b+(y-integrate m (q i))*capEnvelope 0 (N i) t (s i)) :
    let B := KMeansClock.B x
    let a := KMeansClock.A x+B*(y-x)
    integrate p (fun z => atGraph m (fun _ => 0) extMass bOut (edge z) (ext z) a B 0 ((1-y)*b)) ≤ 0 := by
  let B := KMeansClock.B x
  let a := KMeansClock.A x+B*(y-x)
  let w i := integrate m (q i)
  let C i := capEnvelope 0 (N i) t (s i)
  have raw := raw_drift m (fun _ => 0) C w extMass bOut q qout (fun _ _ => 0)
    x y 0 b 0 0 hx mpos mass (by simp [integrate,avg]) incoming cap
    (by simp [integrate,avg])
  have mean := mean_generator p m (fun _ => 0) extMass bOut edge ext q qout a B 0 ((1-y)*b)
    pLaw inside outside
  change integrate p (fun z => atGraph m (fun _ => 0) extMass bOut (edge z) (ext z) a B 0 ((1-y)*b)) ≤ 0
  rw [mean]
  have zero i : (y-w i)*C i=0 := zero_cap m (q i) (N i) t (s i) y mass
    (Npos i) tbound (range i) (colocated i)
  simp only [zero_mul,mul_zero,sub_zero,add_zero,zero_add,max_self,zero,integrate,avg,
    Finset.sum_const_zero] at raw ⊢
  exact raw

#print axioms positive_round
#print axioms zero_round
end KMeansPhysicalDrift
