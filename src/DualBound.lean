import RationalSelection

namespace KMeansHistory
open KMeansBudget

/-- Dual objective of the assignment LP with budget k and opening bounds y≤1. -/
def dualValue [DecidableEq X] (C F : Finset X) (k : ℕ) (α μ : X → ℚ) (rentPrice : ℚ) : ℚ :=
  (∑ j ∈ C, α j) - k*rentPrice - ∑ i ∈ F, μ i

def dualCheck [DecidableEq X] (d : X → X → ℚ) (C F : Finset X)
    (α μ : X → ℚ) (rentPrice : ℚ) : Bool :=
  decide (0 ≤ rentPrice ∧ ∀ i ∈ F, 0 ≤ μ i ∧ (∑ j ∈ C, max (α j - (d j i)^2) 0) ≤ rentPrice+μ i)

/-- A successful rational dual check gives the objective lower bound on
every feasible nonempty reference set, uniformly and without knowing OPT. -/
theorem dual_correct [DecidableEq X] (d : X → X → ℚ) (C F O : Finset X)
    (k : ℕ) (α μ : X → ℚ) (rentPrice : ℚ) (ok : dualCheck d C F α μ rentPrice = true)
    (sub : O ⊆ F) (card : O.card ≤ k) (nonempty : O.Nonempty) :
    dualValue C F k α μ rentPrice ≤ rationalCost d C O := by
  obtain ⟨hl,feas⟩ := of_decide_eq_true ok
  have row (j : X) : α j - ((O.image (d j)).min' (nonempty.image _))^2 ≤
      ∑ i ∈ O, max (α j-(d j i)^2) 0 := by
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (Finset.min'_mem (O.image (d j)) (nonempty.image _))
    rw [← eq]
    exact (le_max_left ..).trans (Finset.single_le_sum (fun i _ => le_max_right (α j-(d j i)^2) 0) hi)
  have both := Finset.sum_le_sum (s:=C) (fun j _ => row j)
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at both
  have col := Finset.sum_le_sum (s:=O) (fun i hi => (feas i (sub hi)).2)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at col
  have fees := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (feas i hi).1)
  have rent := mul_le_mul_of_nonneg_right (show (O.card:ℚ) ≤ k by exact_mod_cast card) hl
  simp only [dualValue,rationalCost,dif_pos nonempty]
  linarith only [both,col,fees,rent]

end KMeansHistory
