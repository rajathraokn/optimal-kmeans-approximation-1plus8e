import SquaredRounding
import KernelDomain

/-! Quantitative transfer from the ideal to the rounded taper in the finite
comparison used in (24). All radii in the comparison are in units of √μ. -/
namespace KMeansPhysicalDrift
open scoped BigOperators
open KMeansSquared KMeansFCI

/-- Two offsets in [0,n] changing by at most 3ζn give a controlled error
after squaring. -/
private theorem square_change (d n a b ζ : ℝ) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (ha : 0 ≤ a) (hA : a ≤ n) (hb : 0 ≤ b) (hB : b ≤ n) (hz : 0 ≤ ζ)
    (diff : |a-b| ≤ 3*ζ*n) : |(d+a)^2-(d+b)^2| ≤ 9*ζ*(d^2+n^2) := by
  have fac : (d+a)^2-(d+b)^2 = (a-b)*(2*d+a+b) := by ring
  rw [fac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*d+a+b)]
  calc
    _ ≤ (3*ζ*n)*(2*d+2*n) := mul_le_mul diff (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by
      nlinarith only [mul_nonneg hz (sq_nonneg (d-n)), mul_nonneg hz (sq_nonneg d)]

private theorem mix (d n τ s : ℝ) :
    capEnvelope d n τ s = (1-s)*(d+n)^2+s*(d+(1-τ)*n)^2 := by
  unfold capEnvelope
  ring

/-- The manuscript's 75 in the cap replacement can be replaced by 9. -/
theorem cap_change (d n τ t ζ s : ℝ) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (ht : 0 ≤ τ) (hT : τ ≤ 1) (ht' : 0 ≤ t) (hT' : t ≤ 1)
    (hz : 0 ≤ ζ) (hZ : ζ ≤ 1/2) (hs : 0 ≤ s) (hS : s ≤ 1)
    (err : |t-τ| ≤ ζ) :
    |capEnvelope d n t s - capEnvelope d ((1-2*ζ)*n) τ s| ≤ 9*ζ*(d^2+n^2) := by
  have hsh : 0 ≤ 1-2*ζ := by linarith
  have hr : 0 ≤ (1-2*ζ)*n := mul_nonneg hsh hn
  have hr' : (1-2*ζ)*n ≤ n := by nlinarith only [mul_nonneg hz hn]
  have hs₀ : |n-(1-2*ζ)*n| ≤ 3*ζ*n := by
    rw [abs_le]
    constructor <;> nlinarith only [mul_nonneg hz hn]
  have hshift : |(1-t) - (1-τ)*(1-2*ζ)| ≤ 3*ζ := by
    obtain ⟨hl,hu⟩ := abs_le.mp err
    rw [abs_le]
    constructor <;> nlinarith only [hl,hu,mul_nonneg hz ht,
      mul_nonneg hz (sub_nonneg.mpr hT),hz]
  have hs₁ : |(1-t)*n-(1-τ)*((1-2*ζ)*n)| ≤ 3*ζ*n := by
    rw [show (1-t)*n-(1-τ)*((1-2*ζ)*n) = ((1-t)-(1-τ)*(1-2*ζ))*n by ring,
      abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right hshift hn
  have a := square_change d n n ((1-2*ζ)*n) ζ hd hn hn le_rfl hr hr' hz hs₀
  have htn : (1-t)*n ≤ n := by nlinarith only [mul_nonneg ht' hn]
  have hτr : (1-τ)*((1-2*ζ)*n) ≤ n := by nlinarith only [mul_nonneg ht hr,hr']
  have b := square_change d n ((1-t)*n) ((1-τ)*((1-2*ζ)*n)) ζ hd hn
    (mul_nonneg (sub_nonneg.mpr hT') hn) htn (mul_nonneg (sub_nonneg.mpr hT) hr) hτr hz hs₁
  rw [mix,mix]
  have e (A B C D : ℝ) : (1-s)*A+s*B-((1-s)*C+s*D) = (1-s)*(A-C)+s*(B-D) := by ring
  rw [e]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hS), abs_of_nonneg hs]
  nlinarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hS),
    mul_le_mul_of_nonneg_left b hs]

/-- At one normalized comparison row (23) pays for the perturbation.
The penalty and the nontaper terms are common to both rows. -/
theorem physical_row (d n τ t ζ s r a P y penalty : ℝ) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (ht : 0 ≤ τ) (hT : τ ≤ 1) (ht' : 0 ≤ t) (hT' : t ≤ 1)
    (hz : 0 ≤ ζ) (hZ : ζ ≤ 1/2) (hs : 0 ≤ s) (hS : s ≤ 1) (hr : 0 ≤ r) (hR : r ≤ 1)
    (err : |t-τ| ≤ ζ) (radius : (1-r)*n^2 ≤ 8*(d^2+1)) :
    rowValue d n t a P y s r penalty ≤
      rowValue d ((1-2*ζ)*n) τ a P y s r penalty + 9*ζ*(9*d^2+8) := by
  have hcap := (abs_le.mp (cap_change d n τ t ζ s hd hn ht hT ht' hT' hz hZ hs hS err)).2
  have hmul := mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr hR)
  have pay : (1-r)*(d^2+n^2) ≤ 9*d^2+8 := by
    nlinarith only [radius, mul_nonneg hr (sq_nonneg d)]
  unfold rowValue
  unfold capEnvelope at hmul
  nlinarith only [hmul,mul_le_mul_of_nonneg_left pay (show 0 ≤ 9*ζ by positivity)]

/-- Transfer the ideal finite comparison to physical radii with a uniform
153ζ allowance. The input second moment is one, including for nonuniform laws. -/
theorem physical_average {ι : Type*} [Fintype ι] (π d n s r penalty : ι → ℝ)
    (τ t ζ a P y bound : ℝ) (hπ : ∀ i, 0 ≤ π i) (hp : ∑ i, π i = 1)
    (hd : ∀ i, 0 ≤ d i) (hn : ∀ i, 0 ≤ n i) (hu : avg π (fun i => (d i)^2) = 1)
    (ht : 0 ≤ τ) (hT : τ ≤ 1) (ht' : 0 ≤ t) (hT' : t ≤ 1) (hz : 0 ≤ ζ) (hZ : ζ ≤ 1/2)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (err : |t-τ| ≤ ζ) (radius : ∀ i, (1-r i)*(n i)^2 ≤ 8*((d i)^2+1))
    (ideal : avg π (fun i => rowValue (d i) ((1-2*ζ)*n i) τ a P y (s i) (r i) (penalty i)) ≤ bound) :
    avg π (fun i => rowValue (d i) (n i) t a P y (s i) (r i) (penalty i)) ≤ bound+153*ζ := by
  let R i := rowValue (d i) ((1-2*ζ)*n i) τ a P y (s i) (r i) (penalty i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (physical_row (d i) (n i) τ t ζ (s i) (r i) a P y (penalty i)
      (hd i) (hn i) ht hT ht' hT' hz hZ (hs i).1 (hs i).2 (hr i).1 (hr i).2 err (radius i)) (hπ i))
  have expd i : π i*(R i+9*ζ*(9*(d i)^2+8)) =
      π i*R i + (π i*(d i)^2)*(81*ζ) + π i*(72*ζ) := by ring
  change _ ≤ ∑ i, π i*(R i+9*ζ*(9*(d i)^2+8)) at h
  simp_rw [expd] at h
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul] at h
  change (∑ i, π i*(d i)^2) = 1 at hu
  rw [hu, one_mul] at h
  change (∑ i, π i*R i) ≤ bound at ideal
  change (∑ i, _) ≤ _
  linarith only [h,ideal]

private theorem avg_scale {ι : Type*} [Fintype ι] (π f : ι → ℝ) (k : ℝ) :
    avg π (fun i => k*f i) = k*avg π f := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem avg_add {ι : Type*} [Fintype ι] (π f h : ι → ℝ) :
    avg π (fun i => f i+h i) = avg π f + avg π h := by
  simp [avg,mul_add,Finset.sum_add_distrib]

private theorem avg_const {ι : Type*} [Fintype ι] (π : ι → ℝ) (hp : ∑ i, π i = 1) (k : ℝ) :
    avg π (fun _ => k) = k := by simp [avg, ← Finset.sum_mul, hp]

private theorem avg_mono {ι : Type*} [Fintype ι] (π f h : ι → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (bound : ∀ i, f i ≤ h i) : avg π f ≤ avg π h :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (hπ i)

/-- Each column's squared external marginal is vᵢ = (1−wᵢ)sᵢ.
Twice the external cross moment is bounded by the sum of those columns. -/
theorem graph_from_external {ι h : Type*} [Fintype h] (mass : h → ℝ)
    (qout : ι → h → ℝ) (v : ι → ℝ) (hm : ∀ z, 0 ≤ mass z)
    (square : ∀ i, ∑ z, mass z*(qout i z)^2 = v i) (i j : ι) :
    2*(∑ z, mass z*qout i z*qout j z) ≤ v i + v j := by
  rw [← square i, ← square j, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun z _ => by
    nlinarith only [mul_nonneg (hm z) (sq_nonneg (qout i z - qout j z))]

/-- The unnormalized quadratic graph interaction contracts to the term
P sᵢ (1−yrᵢ)(1+Dᵢ) after averaging. Here vᵢ = sᵢ (1−yrᵢ). -/
theorem graph_interaction {ι : Type*} [Fintype ι] (π D v : ι → ℝ) (K : ι → ι → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hp : ∑ i, π i = 1) (hD : ∀ i, 0 ≤ D i)
    (unit : avg π D = 1) (graph : ∀ i j, 2*K i j ≤ v i + v j) :
    avg π (fun i => 2 * avg π (fun j => K i j * D j)) ≤ avg π (fun i => v i*(1+D i)) := by
  let c := avg π (fun j => v j * D j)
  have inner i : 2*avg π (fun j => K i j*D j) ≤ v i + c := by
    rw [← avg_scale]
    calc
      _ ≤ avg π (fun j => v i*D j+v j*D j) := by
        apply avg_mono _ _ _ hπ
        intro j
        nlinarith only [mul_le_mul_of_nonneg_right (graph i j) (hD j)]
      _ = _ := by rw [avg_add, avg_scale, unit]; simp [c]
  calc
    _ ≤ avg π (fun i => v i+c) := avg_mono _ _ _ hπ inner
    _ = avg π v + c := by rw [avg_add,avg_const π hp]
    _ = _ := by
      rw [← avg_add π v (fun j => v j*D j)]
      congr 1; funext i; ring

/-- Raw source sum in (24a), including its double sums. The index represents
one target of weight yπᵢ, physical distance σdᵢ and radius σnᵢ. -/
noncomputable def sourceSum {ι : Type*} [Fintype ι] (π d n s : ι → ℝ) (q K : ι → ι → ℝ)
    (a P y V σ t : ℝ) : ℝ :=
  ∑ i, y*π i * ((y-y*avg π (q i))*capEnvelope (σ*d i) (σ*n i) t (s i) +
    a*(y*avg π (q i))*(σ*d i)^2 + (2*P)*V*(y*avg π (q i)) +
    (2*P)*(∑ j, y*π j*K i j*(σ*d j)^2) -
    ∑ j, y*π j*(1-q i j)*max 0 ((σ*d j)^2-a*(σ*d i)^2))

private theorem scale_cap (σ d n t s : ℝ) :
    capEnvelope (σ*d) (σ*n) t s = σ^2*capEnvelope d n t s := by unfold capEnvelope; ring

private theorem scale_posPart (σ d z a : ℝ) :
    max 0 ((σ*z)^2-a*(σ*d)^2) = σ^2*max 0 (z^2-a*d^2) := by
  rw [show (σ*z)^2-a*(σ*d)^2 = σ^2*(z^2-a*d^2) by ring, mul_max_of_nonneg _ _ (sq_nonneg σ)]
  simp

/-- Source weights are written as yπᵢ, the supporting unit of cost is σ²
and V=yσ². This equality performs the normalization even for zero σ. -/
theorem sourceSum_normalize {ι : Type*} [Fintype ι] (π d n s : ι → ℝ) (q K : ι → ι → ℝ)
    (a P y V σ t : ℝ) (hV : V=y*σ^2) :
    sourceSum π d n s q K a P y V σ t = y*V * avg π (fun i =>
      ((1-avg π (q i))*capEnvelope (d i) (n i) t (s i) + a*avg π (q i)*(d i)^2 +
      2*P*y*avg π (q i) - avg π (fun j => (1-q i j)*max 0 ((d j)^2-a*(d i)^2))) +
      P*(2*avg π (fun j => K i j*(d j)^2))) := by
  have pairK i : (∑ j, y*π j*K i j*(σ*d j)^2) = V*avg π (fun j => K i j*(d j)^2) := by
    rw [avg, Finset.mul_sum, hV]
    exact Finset.sum_congr rfl fun j _ => by ring
  have pairPen i : (∑ j, y*π j*(1-q i j)*max 0 ((σ*d j)^2-a*(σ*d i)^2)) =
      V*avg π (fun j => (1-q i j)*max 0 ((d j)^2-a*(d i)^2)) := by
    rw [avg, Finset.mul_sum, hV]
    exact Finset.sum_congr rfl fun j _ => by rw [scale_posPart]; ring
  unfold sourceSum
  rw [← avg_scale]
  unfold avg
  apply Finset.sum_congr rfl; intro i _
  rw [scale_cap, pairK, pairPen, hV]
  unfold avg
  ring

/-- The nonzero-mass and nonzero-cost branch of (24), directly from the raw
source estimate (24a), the graph bound (K), (22), (23), and the outstanding
outer comparison domain. The additive systematic term is 153ζV. -/
theorem drift_of_raw {ι : Type*} [Fintype ι] (boxes : KMeansKernel.remaining)
    (π d n s : ι → ℝ) (q K : ι → ι → ℝ) (x y V g σ t ζ drift : ℝ)
    (hx : 0 ≤ x) (hX : x ≤ 1) (hy : 0 < y) (hY : y ≤ 1) (hV : V=y*σ^2)
    (hπ : ∀ i, 0 ≤ π i) (hp : ∑ i, π i=1) (hd : ∀ i, 0 ≤ d i) (hn : ∀ i, 0 ≤ n i)
    (hunit : avg π (fun i => (d i)^2) = 1)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hq : ∀ i j, 0 ≤ q i j ∧ q i j ≤ 1)
    (ht : 0 ≤ t) (hT : t ≤ 1/2) (hz : 0 ≤ ζ) (hZ : ζ ≤ 1/2)
    (err : |t-(21/25*KMeansClock.slope x)| ≤ ζ)
    (rule : ∀ i j, q i j < 1 → ((1-2*ζ)*n i)*(1-(21/25*KMeansClock.slope x)*q i j) ≤ d i+d j)
    (radius : ∀ i, (1-avg π (q i))*(n i)^2 ≤ 8*((d i)^2+1))
    (graph : ∀ i j, 2*K i j ≤ s i*(1-y*avg π (q i)) + s j*(1-y*avg π (q j)))
    (raw : let P := 4*KMeansClock.slope x
           let a := 1+8*KMeansClock.value x+2*P*(y-x)
           drift-2*P*g*V ≤ -(9*y+2*P*(y-x)^2)*V + sourceSum π d n s q K a P y V σ t) :
    drift ≤ 8*KMeansClock.slope x*g*V + 153*ζ*V := by
  let P := 4*KMeansClock.slope x
  let τ := 21/25*KMeansClock.slope x
  let a := 1+8*KMeansClock.value x+2*P*(y-x)
  let r i := avg π (q i)
  let v i := s i*(1-y*r i)
  let pen i := avg π (fun j => (1-q i j)*max 0 ((d j)^2-a*(d i)^2))
  let common i := (1-r i)*capEnvelope (d i) (n i) t (s i) + a*r i*(d i)^2+2*P*y*r i - pen i
  have rbound i : 0 ≤ r i ∧ r i ≤ 1 := by
    constructor
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (hπ j) (hq i j).1
    · exact (avg_mono π (q i) (fun _ => 1) hπ (fun j => (hq i j).2)).trans (avg_const π hp 1).le
  obtain ⟨_,_,ls,us⟩ := KMeansClock.envelopes x hx
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hτ' : τ ≤ 1 := by dsimp [τ]; linarith
  have nonnegR i : 0 ≤ (1-2*ζ)*n i := mul_nonneg (by linarith) (hn i)
  have ideal := KMeansKernel.finite_comparison_of_remaining boxes π d (fun i => (1-2*ζ)*n i)
    s q x y hπ hp hunit hd nonnegR hs hq hx hX hy hY rule
  have phys := physical_average π d n s r pen τ t ζ a P y (9+2*P*(y-x)^2/y) hπ hp hd hn hunit
    hτ hτ' ht (by linarith) hz hZ hs rbound err radius ideal
  have interaction := graph_interaction π (fun i => (d i)^2) v K hπ hp
    (fun i => sq_nonneg _) hunit graph
  have bounded : avg π (fun i => common i + P*(2*avg π (fun j => K i j*(d j)^2))) ≤
      avg π (fun i => rowValue (d i) (n i) t a P y (s i) (r i) (pen i)) := by
    rw [avg_add,avg_scale]
    calc
      _ ≤ avg π common + P * avg π (fun i => v i*(1+(d i)^2)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left interaction hP) _
      _ = _ := by
        rw [← avg_scale, ← avg_add]; congr 1; funext i
        dsimp only [common,v,rowValue,capEnvelope]
        ring
  change drift-2*P*g*V ≤ -(9*y+2*P*(y-x)^2)*V + sourceSum π d n s q K a P y V σ t at raw
  rw [sourceSum_normalize _ _ _ _ _ _ _ _ _ _ _ _ hV] at raw
  have Vpos : 0 ≤ V := hV ▸ mul_nonneg hy.le (sq_nonneg _)
  have prod := mul_le_mul_of_nonneg_left (bounded.trans phys) (mul_nonneg hy.le Vpos)
  have divcancel : y*V*(2*P*(y-x)^2/y) = V*(2*P*(y-x)^2) := by field_simp
  have loss : y*V*(153*ζ) ≤ V*(153*ζ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hY (mul_nonneg Vpos (show 0 ≤ 153*ζ by positivity))]
  change drift ≤ 8*KMeansClock.slope x*g*V+153*ζ*V
  change drift-2*P*g*V ≤ -(9*y+2*P*(y-x)^2)*V +
    y*V*avg π (fun i => common i + P*(2*avg π (fun j => K i j*(d j)^2))) at raw
  rw [show 8*KMeansClock.slope x=2*P by dsimp [P]; ring]
  linarith only [raw,prod,divcancel,loss]

#print axioms cap_change
#print axioms physical_average
#print axioms graph_from_external
#print axioms graph_interaction
#print axioms sourceSum_normalize
#print axioms drift_of_raw
end KMeansPhysicalDrift
