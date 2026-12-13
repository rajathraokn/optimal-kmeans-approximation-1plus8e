import LPOutput

namespace KMeansLP
open Matrix
open scoped BigOperators

/-- Primal infeasibility, optimal primal/dual vectors, or an improving recession direction. -/
def Result {R C : Type*} [Fintype R] [Fintype C] (a : Matrix R C ℚ) (b : R → ℚ) (c : C → ℚ) : Prop :=
  (∃ w, 0 ≤ w ∧ a.transpose *ᵥ w = 0 ∧ b ⬝ᵥ w < 0) ∨
  (∃ z w, a *ᵥ z ≤ b ∧ 0 ≤ w ∧ a.transpose *ᵥ w = c ∧ c ⬝ᵥ z = b ⬝ᵥ w) ∨
  (∃ v, a *ᵥ v ≤ 0 ∧ c ⬝ᵥ v = 1)

end KMeansLP
