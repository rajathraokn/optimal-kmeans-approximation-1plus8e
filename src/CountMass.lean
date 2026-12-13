import CountScore
import PhysicalActions

namespace KMeansCountLaw
open KMeansOpeningCount KMeansPhysicalCopies
open scoped BigOperators
variable {E T : Type*} [DecidableEq E] [DecidableEq T]

theorem inclusion_exclusion (g : ℝ) (hg : 0 ≤ g) (a : E → ℝ) (out : E → Finset T) (S : Finset E) :
    (∑ e ∈ S, a e) - g*((S.biUnion out).card:ℝ) ≤
      score a (fun e => g*(out e).card) (overlap g out) S := by
  have sym i j : overlap g out i j=overlap g out j i := by
    by_cases h : i=j
    · rw [h]
    · simp [overlap,h,Ne.symm h,Finset.inter_comm]
  have diag i : overlap g out i i=0 := by simp [overlap]
  induction S using Finset.induction_on with
  | empty => simp [score]
  | insert e S fresh ih =>
    have eq : out e ∩ S.biUnion out = S.biUnion (fun j => out e ∩ out j) := by
      ext t
      simp only [Finset.mem_inter,Finset.mem_biUnion]
      constructor
      · rintro ⟨hit, j,mem,hit'⟩; exact ⟨j,mem,hit,hit'⟩
      · rintro ⟨j,mem,hit,hit'⟩; exact ⟨hit,j,mem,hit'⟩
    have le : (out e ∩ S.biUnion out).card ≤ ∑ j ∈ S, (out e ∩ out j).card := by
      rw [eq]; exact Finset.card_biUnion_le
    have u := Finset.card_union_add_card_inter (out e) (S.biUnion out)
    have hcard : ((out e ∪ S.biUnion out).card:ℝ) + (out e ∩ S.biUnion out).card =
      (out e).card + ((S.biUnion out).card:ℝ) := by exact_mod_cast u
    have cap : g*((out e ∩ S.biUnion out).card:ℝ) ≤ ∑ j ∈ S, overlap g out e j := by
      calc
        _ ≤ g*(∑ j ∈ S, ((out e ∩ out j).card:ℝ)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast le) hg
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          simp [overlap,show e≠j from fun h => fresh (h ▸ hj)]
    have rise := score_insert a (fun e => g*(out e).card) (overlap g out) sym diag S e fresh
    simp only [Finset.sum_insert fresh,Finset.biUnion_insert]
    have bal : g*((out e ∪ S.biUnion out).card:ℝ) =
        g*(out e).card+g*(S.biUnion out).card-g*(out e ∩ S.biUnion out).card := by
      have q := congrArg (fun t : ℝ => g*t) hcard
      linarith only [q]
    rw [bal]
    have lift := add_le_add ih (add_le_add_right cap (a e-g*(out e).card))
    linarith only [lift,rise]

/-- Deterministic bound on actual mass change, accounting for simultaneous
deletion of a union and refilling slots at every reset site. -/
theorem mass_change (g : ℝ) (hg : 0 ≤ g) (A R : Finset T) (S : Finset E)
    (out : E → Finset T) (a : E → ℝ) (heavy : ℝ)
    (inside : ∀ i ∈ S, out i ⊆ A)
    (reset : g*(R.card:ℝ) ≤ heavy+∑ e ∈ S, a e) :
    g*(((A \ S.biUnion out) ∪ R).card:ℝ) - g*A.card ≤
      heavy+score a (fun e => g*(out e).card) (overlap g out) S := by
  have keep : S.biUnion out ⊆ A := by intro i hi; obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hi; exact inside e he h
  have card : (((A \ S.biUnion out) ∪ R).card:ℝ) ≤ (A \ S.biUnion out).card + (R.card:ℝ) := by
    exact_mod_cast Finset.card_union_le (A \ S.biUnion out) R
  have remove : ((A \ S.biUnion out).card:ℝ) + (S.biUnion out).card = A.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card keep
  have bon := inclusion_exclusion g hg a out S
  nlinarith only [mul_le_mul_of_nonneg_left card hg,congrArg (g*·) remove,reset,bon]

end KMeansCountLaw
