import FrozenStageA
import EstimatorBridge

/-! Initial Stage A chord error, the near-client GP.26 bound, and the
normalized penalty estimate in GP.30–31. -/
namespace KMeansPlannedEstimator
open KMeansLinkedGrid KMeansStageA KMeansBundleClosing KMeansChordObjective
open scoped BigOperators
variable {ι κ J : Type*}

theorem diagonal_cost (g β q : ℚ) (pos : 0<β) (nn : 0≤q) :
    let q0 := q-(⌊q⌋₊ : ℕ)
    let w : ℚ := if q=(⌊q⌋₊ : ℕ) then 0 else 1
    (g/β)^2*(β*q0)*(β*w-β*q0) ≤ g^2*q := by
  let r := q-(⌊q⌋₊ : ℕ)
  let w : ℚ := if q=(⌊q⌋₊ : ℕ) then 0 else 1
  have rwid : w≤1 := by dsimp [w]; split <;> norm_num
  have rr : 0≤r := sub_nonneg.mpr (Nat.floor_le nn)
  have rq : r≤q := sub_le_self _ (Nat.cast_nonneg _)
  have d : r*(w-r)≤q := ((mul_le_mul_of_nonneg_left (show w-r≤1 by linarith) rr).trans_eq (mul_one _)).trans rq
  change (g/β)^2*(β*r)*(β*w-β*r) ≤ _
  calc
    _ = g^2*(r*(w-r)) := by field_simp [pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left d (sq_nonneg _)

theorem chord_error (g : ℚ) (β q : Point ι) (l : List ι)
    (pos : ∀ i ∈ l,0<β i) (nn : ∀ i ∈ l,0≤q i) :
    error (width β q) (fun i => g/β i) (start β q) l ≤ g^2*(l.map q).sum := by
  induction l with
  | nil => simp [error]
  | cons i l ih =>
    have rest := ih (fun j hj => pos j (by simp [hj])) (fun j hj => nn j (by simp [hj]))
    have head := diagonal_cost g (β i) (q i) (pos i (by simp)) (nn i (by simp))
    change (g/β i)^2*(start β q i)*(width β q i-start β q i)+error _ _ _ l ≤ g^2*(q i+(l.map q).sum)
    change (g/β i)^2*(start β q i)*(width β q i-start β q i) ≤ g^2*q i at head
    rw [mul_add]
    exact add_le_add head rest

/-- At the original q the shortfall- and penalty-squares are centered
at their planned means. Each diagonal chord cost is paid once per star
occurrence in that statistic, independent of its linked-block weight. -/
theorem planned_square (g : ℚ) (β q : Point ι) (l : List ι)
    (pos : ∀ i ∈ l,0<β i) (nn : ∀ i ∈ l,0≤q i) (c outcome : ℚ)
    (startEq : c+affineValue (fun i => g/β i) (start β q) l=outcome) :
    (square (width β q) (fun i => g/β i) c l).eval (start β q) ≤ outcome^2+g^2*(l.map q).sum := by
  rw [eval_square,startEq]
  exact add_le_add_right (chord_error g β q l pos nn) _

/-- The parameter interval σ/2 ≤ ν ≤ σ controls the smoothed positive
part of a shortfall uniformly, including both endpoints. -/
theorem smoothing (σ ν : ℚ) (hn : 0<ν) (low : σ/2≤ν) (high : ν≤σ) :
    σ^2/(4*ν)+ν≤(5/4)*σ := by
  apply (le_sub_iff_add_le).mp
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0≤4*ν-σ by linarith) (sub_nonpos.mpr high)]

theorem near_planned_upper (S : Finset κ) (w c errorZ : κ → ℚ) (g γ K errU U σ ν : ℚ)
    (hg : 0≤g) (hgma : 0≤γ) (weight : ∀ s ∈ S,0≤w s) (total : ∑ s ∈ S,w s≤K)
    (deficit : ∀ s ∈ S,0≤c s ∧ c s≤1) (unit : U≤1) (uBound : errU≤g*U)
    (star : ∀ s ∈ S,errorZ s ≤ γ^2*(c s)^2+g*(1+γ)*c s)
    (variance : 2*g+2*K^2*(γ^2+g*(1+γ))+g*K≤σ^2)
    (hn : 0<ν) (low : σ/2≤ν) (high : ν≤σ) :
    (2*errU+2*K*(∑ s ∈ S,w s*errorZ s)+g*K)/(4*ν)+ν ≤ (5/4)*σ := by
  have nnK := (Finset.sum_nonneg weight).trans total
  let B := γ^2+g*(1+γ)
  have positive : 0≤B := by dsimp [B]; positivity
  have oneTerm (s : κ) (hs : s ∈ S) : errorZ s≤B := by
    obtain ⟨cl,cu⟩ := deficit s hs
    have cs := pow_le_pow_left₀ cl cu 2
    have cg := mul_le_mul_of_nonneg_left cu (show 0≤g*(1+γ) by positivity)
    dsimp [B]
    nlinarith only [star s hs,mul_le_mul_of_nonneg_left cs (sq_nonneg γ),cg]
  have sum : (∑ s ∈ S,w s*errorZ s)≤K*B := by
    calc
      _ ≤ ∑ s ∈ S,w s*B := Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (oneTerm s hs) (weight s hs)
      _ = (∑ s ∈ S,w s)*B := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right total positive
  have all : 2*errU+2*K*(∑ s ∈ S,w s*errorZ s)+g*K ≤ σ^2 := by
    have l := mul_le_mul_of_nonneg_left sum (show 0≤2*K by linarith)
    dsimp [B] at l
    nlinarith only [l,variance,uBound,mul_le_mul_of_nonneg_left unit hg]
  exact (add_le_add_left (div_le_div_of_nonneg_right all (by positivity)) ν).trans (smoothing σ ν hn low high)

theorem near_planned (S : Finset κ) (w c errorZ : κ → ℚ) (g γ K errU U σ ν : ℚ)
    (hg : 0≤g) (hgma : 0≤γ) (weight : ∀ s ∈ S,0≤w s) (total : ∑ s ∈ S,w s≤K)
    (deficit : ∀ s ∈ S,0≤c s ∧ c s≤1) (unit : U≤1) (uBound : errU≤g*U)
    (star : ∀ s ∈ S,errorZ s ≤ γ^2*(c s)^2+g*(1+γ)*c s)
    (variance : σ^2=2*g+2*K^2*(γ^2+g*(1+γ))+g*K)
    (hn : 0<ν) (low : σ/2≤ν) (high : ν≤σ) :
    (2*errU+2*K*(∑ s ∈ S,w s*errorZ s)+g*K)/(4*ν)+ν ≤ (5/4)*σ :=
  near_planned_upper S w c errorZ g γ K errU U σ ν hg hgma weight total deficit unit uBound star
    variance.ge hn low high

theorem planned_penalty (S : Finset κ) (c errorZ : κ → ℚ) (g γ : ℚ)
    (each : ∀ s ∈ S,errorZ s≤g*(1+γ)*c s) :
    4*(∑ s ∈ S,errorZ s)≤4*g*(1+γ)*(∑ s ∈ S,c s) := by
  have h := Finset.sum_le_sum each
  rw [← Finset.mul_sum] at h
  nlinarith only [h]

/-- Joint aggregate bound in the nonzero-deficit case. The cost and the
penalty are both evaluated after the special-star settlement. -/
theorem actual_penalty (C : Finset J) (V charge : J → ℚ) (Ω η γ C0 Pen : ℚ)
    (hΩ : 0<Ω) (hg : 0<γ) (hc : 0<C0) (small : η<2)
    (cost : ∀ j ∈ C,0≤charge j) (total : Ω=∑ j ∈ C,V j)
    (comparison : (∑ j ∈ C,charge j)/Ω+4*Pen/(γ*C0) ≤ 1+η/2) (np : 0≤Pen) :
    Pen < γ*C0/2 ∧ (∑ j ∈ C,charge j) ≤ (1+η/2)*(∑ j ∈ C,V j) := by
  have denom := mul_pos hg hc
  have charges := div_nonneg (Finset.sum_nonneg cost) hΩ.le
  have p := div_nonneg (show 0≤4*Pen by linarith) denom.le
  constructor
  · have h : 4*Pen/(γ*C0)<2 := by linarith
    have bound := (div_lt_iff₀ denom).mp h
    linarith
  · rw [← total]
    exact (div_le_iff₀ hΩ).mp (by linarith only [comparison,p])

#print axioms planned_square
#print axioms near_planned
#print axioms actual_penalty
end KMeansPlannedEstimator
