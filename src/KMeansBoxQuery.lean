import Mathlib

/-! Common interface between the k-means and OpenAI k-median toolchains. -/
namespace KMeansBoxQuery
open scoped BigOperators

structure Question where
  rows : ℕ
  cols : ℕ
  coeff : Matrix (Fin rows) (Fin cols) ℤ
  rhs : Fin rows → ℤ
  bound : ℕ

/-- Feasibility over the rationals, including the closed coordinate box. -/
def Question.HasWitness (q : Question) : Prop :=
  ∃ x : Fin q.cols → ℚ,
    (∀ i, (∑ j, (q.coeff i j : ℚ) * x j) ≤ (q.rhs i : ℚ)) ∧
    ∀ j, |x j| ≤ (q.bound : ℚ)

end KMeansBoxQuery
