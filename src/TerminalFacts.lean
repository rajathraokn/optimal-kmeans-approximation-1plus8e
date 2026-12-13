import TerminalScan

namespace KMeansCompletion

theorem after_pick_smaller [DecidableEq U] (C : Finset J) (unit : J → Finset U)
    (i : J) (hi : i ∈ C) (h : (unit i).Nonempty) :
    (C.filter (fun j => Disjoint (unit i) (unit j))).card < C.card := by
  apply Finset.card_lt_card
  exact Finset.filter_ssubset.mpr ⟨i,hi,fun d => h.ne_empty ((Finset.disjoint_self_iff_empty _).mp d)⟩

theorem through_overlap [PseudoMetricSpace X] (j i t f : X) (r s : ℝ)
    (closeJ : dist j t ≤ r) (closeI : dist i t ≤ s)
    (chosen : dist i f ≤ s) (earlier : s ≤ r) : dist j f ≤ 3*r := by
  have a := dist_triangle j t f
  have b := dist_triangle t i f
  rw [dist_comm t i] at b
  linarith

theorem hits_earlier [DecidableEq U] {unit : J → Finset U} {D : Finset J}
    {i j : J} {R : J → ℚ} (ovr : ¬ Disjoint (unit i) (unit j)) (price : R i ≤ R j)
    (picked : i ∈ D) : ∃ t ∈ D, R t ≤ R j ∧ ¬ Disjoint (unit t) (unit j) := by
  refine ⟨i, ?_, ?_⟩
  · exact picked
  · exact ⟨price, ovr⟩

theorem insert_separated [DecidableEq J] (D : Finset J) (unit : J → Finset U)
    (i : J) (pair : (↑D : Set J).PairwiseDisjoint unit)
    (away : ∀ j ∈ D, Disjoint (unit i) (unit j)) :
    (↑(insert i D) : Set J).PairwiseDisjoint unit := by
  intro a ha b hb ne
  rcases Finset.mem_insert.mp ha with ai | ad <;> rcases Finset.mem_insert.mp hb with bi | bd
  · exact (ne (ai.trans bi.symm)).elim
  · rw [ai]; exact away b bd
  · rw [bi]; exact (away a ad).symm
  · exact pair ad bd ne

end KMeansCompletion
