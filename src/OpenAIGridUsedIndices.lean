import OpenAIGridFinalB
import GridRun
namespace KMeansLP.GridEncoding
open OAI.MetricKMedian Binary Binary.Automatic KMeansInitialSlots
noncomputable section

/-- Order-preserving indices of the labels to number. Keep the fallback even with count zero. -/
def usedIndices (counts : List ℕ) :=
  (List.range counts.length).filter fun i => decide (i = 0) || decide (0 < counts[i]?.getD 0)

@[fun_prop] theorem usedIndices_poly : Poly usedIndices := by
  unfold usedIndices
  apply Poly.list_filter <;> fun_prop

variable {α : Type} [LinearOrder α]

theorem usedIndices_exact (F : Finset α) (h : F.Nonempty) (c : α → ℕ) (d : ℕ) (hd : 0 < d) :
    usedIndices (F.sort.map c) =
      (insert (F.min' h) ((KMeansInitialSlots.active F c d).image Prod.fst)).sort.map
        (fun a => F.sort.idxOf a) := by
  have eq : insert (F.min' h) ((KMeansInitialSlots.active F c d).image Prod.fst) =
      F.filter (fun a => a = F.min' h ∨ 0 < c a) := by
    ext a
    rw [Finset.mem_insert,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨⟨b,i⟩,hb,rfl⟩)
      · exact ⟨F.min'_mem h,Or.inl rfl⟩
      · obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hb
        exact ⟨(Finset.mem_product.mp hm).1,Or.inr (lt_of_le_of_lt (Nat.zero_le _) hlt)⟩
    · rintro ⟨ha,rfl | hp⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨(a,⟨0,hd⟩),Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩,hp⟩,rfl⟩
  unfold usedIndices
  rw [eq,←orderedFilter,List.length_map,sorted_positions,List.filter_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro a ha
  have b := List.idxOf_lt_length_iff.mpr ha
  have zero : F.sort.idxOf a = 0 ↔ a = F.min' h := by
    have m : F.sort.idxOf (F.min' h) = 0 := by rw [sorted_min F h]; simp
    rw [←m,same_position F _ _ ((Finset.mem_sort _).mp ha) (F.min'_mem h)]
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def,Bool.or_eq_true,decide_eq_true_eq,List.getElem?_map,
    List.getElem?_eq_getElem b,Option.map_some,Option.getD_some,List.getElem_idxOf,zero]

#print axioms usedIndices_poly
#print axioms usedIndices_exact
end
end KMeansLP.GridEncoding
