import SquaredRounding

/-!
# Radius bounds for metric k-means

The final theorem formalizes equations (22) and (23) of the manuscript from the
physical radius rule and the triangle bound. Each declaration credits its proof
author. Model prompts and returned proofs are in the adjacent submissions.json.
-/

open scoped BigOperators
namespace KMeansLocalLemmas


/-- Qwen3.5 9B. The squared cap as a mixture of the two squared endpoints. -/
theorem cap_mix (d n τ s : ℝ) :
    KMeansSquared.capEnvelope d n τ s =
      (1-s)*(d+n)^2+s*(d+(1-τ)*n)^2 := by
  unfold KMeansSquared.capEnvelope
  ring_nf

/-- Qwen3.5 9B. An identity for the slack in the rounded taper comparison. -/
theorem taper_slack (ζ τ τhat q : ℝ) :
    1-τhat*q-(1-2*ζ)*(1-τ*q) =
      (τ+ζ-τhat)*q + ζ*(1-q) + 2*ζ*(1/2-τ*q) := by
  ring_nf

/-- gpt-oss 20B. Sign control for the rounded taper, using the preceding identity. -/
theorem taper_factor (ζ τ τhat q : ℝ)
    (hz : 0 ≤ ζ) (ht : 0 ≤ τ) (hT : τ ≤ 1/2) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (herr : |τhat-τ| ≤ ζ) :
    (1-2*ζ)*(1-τ*q) ≤ 1-τhat*q := by
  have hdiff : 1 - τhat * q - (1 - 2 * ζ) * (1 - τ * q) =
      (τ + ζ - τhat) * q + ζ * (1 - q) + 2 * ζ * (1 / 2 - τ * q) := by
    simpa using (taper_slack ζ τ τhat q)
  have hnonneg : 0 ≤ (τ + ζ - τhat) * q + ζ * (1 - q) + 2 * ζ * (1 / 2 - τ * q) := by
    have h1 : 0 ≤ τ + ζ - τhat := by
      have : τhat - τ ≤ ζ := (abs_le.mp herr).2
      linarith
    have h2 : 0 ≤ 1 - q := by
      have : q ≤ 1 := hQ
      linarith
    have h3 : 0 ≤ 1 / 2 - τ * q := by
      have : τ * q ≤ τ * 1 := mul_le_mul_of_nonneg_left hQ ht
      have : τ * 1 ≤ 1 / 2 := by
        have : τ ≤ 1 / 2 := hT
        linarith
      linarith
    have : 0 ≤ (τ + ζ - τhat) * q := mul_nonneg h1 hq
    have : 0 ≤ ζ * (1 - q) := mul_nonneg hz h2
    have : 0 ≤ 2 * ζ * (1 / 2 - τ * q) := by
      have : 0 ≤ 2 * ζ := mul_nonneg (by norm_num) hz
      exact mul_nonneg this h3
    linarith
  have : 0 ≤ 1 - τhat * q - (1 - 2 * ζ) * (1 - τ * q) := by
    simpa [hdiff] using hnonneg
  exact sub_nonneg.mp this

/-- Codex. Apply the taper inequality to the physical radius and divide by a positive scale. -/
theorem normalized_radius (ζ τ τhat q N D a b scale : ℝ)
    (hz : 0 ≤ ζ) (ht : 0 ≤ τ) (hT : τ ≤ 1/2) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (herr : |τhat-τ| ≤ ζ) (hN : 0 ≤ N) (hscale : 0 < scale)
    (hphys : N*(1-τhat*q) ≤ D) (htri : D ≤ a+b) :
    ((1-2*ζ)*N/scale)*(1-τ*q) ≤ a/scale+b/scale := by
  have h := mul_le_mul_of_nonneg_left (taper_factor ζ τ τhat q hz ht hT hq hQ herr) hN
  calc
    _ = N*((1-2*ζ)*(1-τ*q))/scale := by ring
    _ ≤ (a+b)/scale := div_le_div_of_nonneg_right (h.trans (hphys.trans htri)) hscale.le
    _ = _ := add_div _ _ _

/-- Qwen3.5 9B. The physical radius is at most twice the distance on a live edge. -/
theorem radius_twice (N d τhat q : ℝ) (hN : 0 ≤ N)
    (hT : τhat ≤ 1/2) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hphys : N*(1-τhat*q) ≤ d) : N ≤ 2*d := by
  have h1 : τhat * q ≤ 1 / 2 := by nlinarith [hT, hq]
  have h2 : τhat * q ≤ 1 / 2 := by nlinarith [hT, hQ]
  have h3 : N * (1 - τhat * q) ≥ N * (1 / 2) := by nlinarith [hN, h1]
  have h4 : N * (1 / 2) ≤ d := by nlinarith [hphys, h3]
  linarith

/-- Qwen3.5 9B. Pointwise squared-radius charge when the geometric inequality holds. -/
theorem radius_if_live (N d c b q : ℝ) (hN : 0 ≤ N) (_hd : 0 ≤ d)
    (hq : 0 ≤ q) (hgeom : N ≤ 2*d) (hcost : d^2 ≤ 2*c+2*b) :
    (1-q)*N^2 ≤ 8*(c+b) := by
  have hN_sq : N^2 ≤ 4*d^2 := by nlinarith [pow_le_pow_left₀ hN hgeom 2]
  have hcost' : 8*(c+b) ≥ 4*d^2 := by nlinarith [hcost]
  have hq_nonneg : 0 ≤ q := hq
  have h_one_sub_q : 1-q ≤ 1 := by linarith
  have h_N_sq_le_4_d_sq : N^2 ≤ 4*d^2 := hN_sq
  nlinarith [hN_sq, hcost', mul_nonneg hq (sq_nonneg N)]

/-- Codex. A probability-one edge contributes zero even if the radius rule gives no upper bound. -/
theorem point_radius (N d c b q : ℝ)
    (hN : 0 ≤ N) (hd : 0 ≤ d) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hr : q < 1 → N ≤ 2*d) (hcost : d^2 ≤ 2*c+2*b) :
    (1-q)*N^2 ≤ 8*(c+b) := by
  by_cases h : q < 1
  · exact radius_if_live N d c b q hN hd hq (hr h) hcost
  · have eq : q = 1 := le_antisymm hQ (le_of_not_gt h)
    rw [eq]
    nlinarith only [hcost, sq_nonneg d]

/-- Codex. Express the weighted surviving charge in terms of the mean probability. -/
theorem survivor_sum {ι : Type*} [Fintype ι] (p q : ι → ℝ) (N : ℝ)
    (hp1 : ∑ i, p i = 1) :
    (∑ i, p i*((1-q i)*N^2)) = (1-∑ i, p i*q i)*N^2 := by
  calc
    _ = (∑ i, (p i - p i*q i))*N^2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [Finset.sum_sub_distrib,hp1]

/-- Codex. Express the weighted squared costs in terms of their mean. -/
theorem cost_sum {ι : Type*} [Fintype ι] (p c : ι → ℝ) (b μ : ℝ)
    (hp1 : ∑ i, p i = 1) (hm : ∑ i, p i*c i = μ) :
    (∑ i, p i*(8*(b+c i))) = 8*(b+μ) := by
  calc
    _ = (∑ i, (p i*b+p i*c i))*8 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,hp1,hm]; ring

/-- Codex. Sum the pointwise bounds and divide by the positive mean cost. -/
theorem averaged_radius {ι : Type*} [Fintype ι] (p q d c : ι → ℝ) (N b μ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hm : ∑ i, p i*c i = μ) (hμ : 0 < μ)
    (hN : 0 ≤ N) (hd : ∀ i, 0 ≤ d i) (hq : ∀ i, 0 ≤ q i) (hQ : ∀ i, q i ≤ 1)
    (hr : ∀ i, q i < 1 → N ≤ 2*d i) (hcost : ∀ i, (d i)^2 ≤ 2*b+2*c i) :
    (1-(∑ i, p i*q i))*N^2/μ ≤ 8*(b/μ+1) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left
      (point_radius N (d i) b (c i) (q i) hN (hd i) (hq i) (hQ i) (hr i) (hcost i)) (hp i))
  rw [survivor_sum p q N hp1, cost_sum p c b μ hp1 hm] at h
  calc
    _ ≤ 8*(b+μ)/μ := div_le_div_of_nonneg_right h hμ.le
    _ = _ := by field_simp

/-- Equations (22) and (23) for one target. The index ranges over the comparison
population, with probabilities `p`. The two geometric inputs are the one-sided
physical radius rule when `q i < 1` and the triangle bound on the distance.
Codex assembled these bounds with the definitions of the normalized costs. -/
theorem manuscript_radius_bounds {ι : Type*} [Fintype ι]
    (p q d c : ι → ℝ) (N b μ ζ τ τhat : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hm : ∑ i, p i * c i = μ)
    (hμ : 0 < μ) (hN : 0 ≤ N) (hb : 0 ≤ b) (hc : ∀ i, 0 ≤ c i)
    (hd : ∀ i, 0 ≤ d i) (hq : ∀ i, 0 ≤ q i) (hQ : ∀ i, q i ≤ 1)
    (hz : 0 ≤ ζ) (ht : 0 ≤ τ) (hT : τ ≤ 1 / 2) (hhat : τhat ≤ 1 / 2)
    (herr : |τhat - τ| ≤ ζ)
    (rule : ∀ i, q i < 1 → N * (1 - τhat * q i) ≤ d i)
    (triangle : ∀ i, d i ≤ Real.sqrt b + Real.sqrt (c i)) :
    (∀ i, q i < 1 →
      ((1 - 2*ζ)*N/Real.sqrt μ)*(1 - τ*q i) ≤ Real.sqrt (b/μ) + Real.sqrt (c i/μ)) ∧
    (1 - ∑ i, p i*q i)*N^2/μ ≤ 8*(b/μ + 1) := by
  constructor
  · intro i hi
    rw [Real.sqrt_div hb, Real.sqrt_div (hc i)]
    exact normalized_radius ζ τ τhat (q i) N (d i) (Real.sqrt b) (Real.sqrt (c i))
      (Real.sqrt μ) hz ht hT (hq i) (hQ i) herr hN (Real.sqrt_pos.2 hμ) (rule i hi) (triangle i)
  · apply averaged_radius p q d c N b μ hp hp1 hm hμ hN hd hq hQ
    · intro i hi
      exact radius_twice N (d i) τhat (q i) hN hhat (hq i) (hQ i) (rule i hi)
    · intro i
      nlinarith only [pow_le_pow_left₀ (hd i) (triangle i) 2,
        sq_nonneg (Real.sqrt b - Real.sqrt (c i)), Real.sq_sqrt hb, Real.sq_sqrt (hc i)]

/- Separate proofs by gpt-oss 20B on the same pair of identities as Qwen. -/
namespace IndependentReplay

theorem cap_mix (d n τ s : ℝ) :
    KMeansSquared.capEnvelope d n τ s =
      (1-s)*(d+n)^2+s*(d+(1-τ)*n)^2 := by
  unfold KMeansSquared.capEnvelope
  ring

theorem taper_slack (ζ τ τhat q : ℝ) :
    1-τhat*q-(1-2*ζ)*(1-τ*q) =
      (τ+ζ-τhat)*q + ζ*(1-q) + 2*ζ*(1/2-τ*q) := by
  ring

end IndependentReplay

#print axioms cap_mix
#print axioms taper_slack
#print axioms taper_factor
#print axioms normalized_radius
#print axioms radius_twice
#print axioms radius_if_live
#print axioms point_radius
#print axioms survivor_sum
#print axioms cost_sum
#print axioms averaged_radius
#print axioms manuscript_radius_bounds
#print axioms IndependentReplay.cap_mix
#print axioms IndependentReplay.taper_slack

end KMeansLocalLemmas
