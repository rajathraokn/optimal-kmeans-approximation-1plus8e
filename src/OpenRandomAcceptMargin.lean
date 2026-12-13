import Mathlib.Tactic
namespace KMeansHistory
noncomputable section
open scoped BigOperators

/-- Uniform success probability for a cost-and-budget filter on a positive LP. -/
theorem random_accept_margin (h b β L eligible good : ℝ) (bp : 0 < β) (lp : 0 < L)
    (mass : 1-h ≤ eligible) (tail : (β*L)*(eligible-good) ≤ (1-h)*b*L) :
    (1-h)*(1-b/β) ≤ good := by
  have t : β*(eligible-good) ≤ (1-h)*b := (le_of_mul_le_mul_right (by nlinarith only [tail]) lp)
  have m := mul_le_mul_of_nonneg_left mass bp.le
  apply le_of_mul_le_mul_left _ bp
  have eq : β*((1-h)*(1-b/β)) = β*(1-h)-(1-h)*b := by field_simp
  rw [eq]
  linarith only [t,m]
#print axioms random_accept_margin
end
end KMeansHistory
