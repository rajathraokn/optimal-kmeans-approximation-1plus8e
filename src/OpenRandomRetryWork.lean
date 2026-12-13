import Mathlib.Tactic
namespace KMeansHistory
noncomputable section
open scoped BigOperators

/-- A success probability of at least s gives at most 1/s expected trials,
uniformly over all truncations of the rejection loop. -/
theorem random_retry_work (s miss : ℝ) (sp : 0 < s) (sn : 0 ≤ miss)
    (sm : miss ≤ 1-s) (N : ℕ) : ∑ i ∈ Finset.range N, miss^i ≤ 1/s :=
  by
    have telescopes := geom_sum_mul miss N
    have nonneg : 0 ≤ ∑ i ∈ Finset.range N, miss^i := Finset.sum_nonneg fun _ _ => pow_nonneg sn _
    apply (le_div_iff₀ sp).mpr
    have cap := mul_nonneg nonneg (show 0 ≤ 1-miss-s by linarith)
    have positive := pow_nonneg sn N
    
    have hsm : s ≤ 1 - miss := by
      have : miss ≤ 1 - s := sm
      linarith
    
    have hmul : (∑ i ∈ Finset.range N, miss ^ i) * s ≤ (∑ i ∈ Finset.range N, miss ^ i) * (1 - miss) :=
      mul_le_mul_of_nonneg_left hsm nonneg
    
    have htel : (∑ i ∈ Finset.range N, miss ^ i) * (1 - miss) = 1 - miss ^ N := by
      
      have := telescopes
      
      linarith only [telescopes]
    
    have hle : (∑ i ∈ Finset.range N, miss ^ i) * s ≤ 1 - miss ^ N := by
      simpa [htel] using hmul
    
    have hsub : 1 - miss ^ N ≤ (1 : ℝ) := by
      have : 0 ≤ miss ^ N := positive
      linarith
    
    exact le_trans hle hsub
#print axioms random_retry_work
end
end KMeansHistory
