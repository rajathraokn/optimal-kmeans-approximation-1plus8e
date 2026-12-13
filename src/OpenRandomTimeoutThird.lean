import Mathlib.Tactic
namespace KMeansHistory
noncomputable section
open scoped BigOperators

/-- A per-restriction trial cap linear in the number of restrictions gives
an overall timeout probability at most one third. -/
theorem random_timeout_third (s : ℝ) (sp : 0 < s) (one : s ≤ 1) (M N : ℕ)
    (fuel : 3*(M:ℝ) ≤ N*s) (sumBound : ∑ i ∈ Finset.range N, (1-s)^i ≤ 1/s) :
    (M:ℝ)*(1-s)^N ≤ 1/3 := by
  let q := 1-s
  have qp : 0 ≤ q := sub_nonneg.mpr one
  have qo : q ≤ 1 := by dsimp [q]; linarith
  have total : (N:ℝ)*q^N ≤ ∑ i ∈ Finset.range N, q^i := by
    calc
      _ = ∑ _ ∈ Finset.range N, q^N := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one qp qo (Finset.mem_range.mp hi).le
  have h := (le_div_iff₀ sp).mp (total.trans sumBound)
  have f := mul_le_mul_of_nonneg_right fuel (pow_nonneg qp N)
  change (M:ℝ)*q^N ≤ _
  nlinarith only [h,f]
#print axioms random_timeout_third
end
end KMeansHistory
