import Accuracy
import ExactBudget

/-! Equations (31)–(33) with the actual squared cost of a physical leaf
and the probability of satisfying the additive count budget. -/
namespace KMeansAccuracy
open KMeansBudget
open scoped BigOperators Classical
noncomputable section

/-- Adding the per-client floor costs only ηL. Applying preparation
to that sum gives exactly the (1+η)^2 factor in (32). -/
theorem prepared_total (C : Finset I) (initial fractional : I → ℝ) (L floor η : ℝ)
    (nonneg : ∀ i ∈ C, 0 ≤ fractional i) (hη : 0 ≤ η) (hfloor : 0 ≤ floor)
    (lp : ∑ i ∈ C, fractional i ≤ L) (floorBudget : C.card*floor ≤ η*L)
    (prep : ∑ i ∈ C, initial i ≤ (1+η)*∑ i ∈ C, max (fractional i) floor) :
    ∑ i ∈ C, initial i ≤ (1+η)^2*L := by
  have term i (hi : i ∈ C) : max (fractional i) floor ≤ fractional i+floor :=
    max_le (by linarith) (by linarith only [nonneg i hi])
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib] at sum
  simp only [Finset.sum_const,nsmul_eq_mul] at sum
  have total : (∑ i ∈ C, max (fractional i) floor) ≤ (1+η)*L := by
    nlinarith only [sum,lp,floorBudget]
  have lift := mul_le_mul_of_nonneg_left total (by linarith : 0 ≤ 1+η)
  nlinarith only [lift,prep]

#print axioms prepared_total
end
end KMeansAccuracy
