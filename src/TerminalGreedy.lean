import TerminalFacts

namespace KMeansCompletion
open KMeansHistory

theorem scan_valid [LinearOrder J] [DecidableEq U] (unit : J → Finset U) (radius : J → ℚ)
    (n : ℕ) (C : Finset J) (enough : C.card ≤ n) (live : ∀ j ∈ C, (unit j).Nonempty) :
    let D := scan unit radius n C
    D ⊆ C ∧ (↑D : Set J).PairwiseDisjoint unit ∧
      ∀ j ∈ C, ∃ i ∈ D, radius i ≤ radius j ∧ ¬ Disjoint (unit i) (unit j) := by
  induction n generalizing C with
  | zero =>
    have e : C=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero enough)
    simp [e,scan]
  | succ n ih =>
    by_cases nonempty : C.Nonempty
    · let i := sortedPick C radius (C.min' nonempty)
      let rest := C.filter fun j => Disjoint (unit i) (unit j)
      have hi : i ∈ C := pick_mem C radius nonempty
      have sub : rest ⊆ C := Finset.filter_subset _ _
      have decrease : rest.card < C.card := after_pick_smaller C unit i hi (live i hi)
      obtain ⟨sel,pair,covers⟩ := ih rest (by omega) (fun j hj => live j (sub hj))
      simp only [scan,dif_pos nonempty]
      change insert i (scan unit radius n rest) ⊆ C ∧ _
      refine ⟨Finset.insert_subset hi (sel.trans sub),insert_separated _ _ _ pair
        (fun j hj => (Finset.mem_filter.mp (sel hj)).2),?_⟩
      intro j hj
      by_cases dis : Disjoint (unit i) (unit j)
      · obtain ⟨a,ha,le,ovr⟩ := covers j (Finset.mem_filter.mpr ⟨hj,dis⟩)
        exact ⟨a,Finset.mem_insert_of_mem ha,le,ovr⟩
      · exact hits_earlier dis (pick_le C radius nonempty hj) (Finset.mem_insert_self ..)
    · have e := Finset.not_nonempty_iff_eq_empty.mp nonempty
      simp [e,scan]

#print axioms scan_valid
end KMeansCompletion
