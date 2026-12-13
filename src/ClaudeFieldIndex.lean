import ClaudeFieldEntry

/-!
# The encoded index lists of the slack-form query

OpenAI's pinned Lean 4.34.1 only. From the client mask and the facility mask, machines build the
word lists of the index words of `ClaudeFieldEntry`, in the orders of `columns`, `constraintRows`,
`rowList` and `colList`:

* `maskIndices_mask`: the set bits of a mask are the sorted sites, as `ptW` words.
* `pairsW`, `columnsW`, `constraintRowsW`, `rowIdxW` and `colIdxW` assemble the lists from the two
  site lists with `pairProduct`, `tagMap` and concatenation, and their `_mask` theorems identify
  them on the masks `mask C` and `mask F`.
-/

namespace KMeansLP.FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansLP.QueryInput

/-- The set bits of `mask S` are the indices of the sorted sites of `S`: both lists are strictly
increasing and have the same members. -/
private theorem mask_filter_eq {n : ℕ} (S : Finset (Fin n)) :
    (List.range n).filter (fun i => (mask S)[i]?.getD false) =
      (ascending S).map (fun j : S => j.val.val) := by
  apply List.SortedLT.eq_of_mem_iff
  · exact (List.pairwise_lt_range.filter _).sortedLT
  · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact (Finset.sortedLT_sort S.attach).pairwise
  · intro a
    simp only [mask, ascending, List.mem_filter, List.mem_range, List.getElem?_ofFn,
      List.mem_map, Finset.mem_sort, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨ha, hp⟩
      rw [dite_eq_left ha, Option.getD_some, decide_eq_true_eq] at hp
      exact ⟨⟨a, ha⟩, hp, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b.isLt, ?_⟩
      rw [dite_eq_left b.isLt, Option.getD_some, decide_eq_true_eq]
      exact hb

/-- `List.product` of two mapped lists, followed by a map. -/
private theorem product_map_map {α β γ δ ε : Type*} (f : α → γ) (g : β → δ) (h : γ × δ → ε)
    (xs : List α) (ys : List β) :
    ((xs.map f).product (ys.map g)).map h = (xs.product ys).map (fun p => h (f p.1, g p.2)) := by
  simp only [List.product, List.map_flatMap, List.flatMap_map, List.map_map]
  rfl

theorem maskIndices_mask {n : ℕ} (S : Finset (Fin n)) :
    maskIndices (mask S) = WordList.encode ((ascending S).map ptW) := by
  rw [maskIndices_eq, mask_length, mask_filter_eq, List.map_map]
  rfl

/-- The client-facility pairs, as `pW` words. -/
noncomputable def pairsW (cm fm : List Bool) : List Bool :=
  pairProduct (pairBits (maskIndices cm, maskIndices fm))

/-- The primal columns, as `colW` words. -/
noncomputable def columnsW (cm fm : List Bool) : List Bool :=
  tagMap [false] (pairsW cm fm) ++ tagMap [true] (maskIndices fm)

/-- The primal rows, as `rowW` words. -/
noncomputable def constraintRowsW (cm fm : List Bool) : List Bool :=
  tagMap [false] (maskIndices cm) ++ tagMap [true, false] (pairsW cm fm) ++
    WordList.encode [[true, true, false]] ++ tagMap [true, true, true, false] (maskIndices fm) ++
    tagMap [true, true, true, true, false] (pairsW cm fm) ++
    tagMap [true, true, true, true, true] (maskIndices fm)

/-- The joint rows, as `jrW` words. -/
noncomputable def rowIdxW (cm fm : List Bool) : List Bool :=
  tagMap [false] (constraintRowsW cm fm) ++ tagMap [true, false] (columnsW cm fm) ++
    tagMap [true, true, false] (columnsW cm fm) ++
    tagMap [true, true, true, false] (constraintRowsW cm fm) ++
    WordList.encode [[true, true, true, true]]

/-- The slack-form columns, as `scW` words. -/
noncomputable def colIdxW (cm fm : List Bool) : List Bool :=
  tagMap [false, false] (columnsW cm fm) ++ tagMap [false, true] (constraintRowsW cm fm) ++
    tagMap [true] (rowIdxW cm fm)

theorem pairsW_mask {n : ℕ} (C F : Finset (Fin n)) :
    pairsW (mask C) (mask F) =
      WordList.encode (((ascending C).product (ascending F)).map pW) := by
  rw [pairsW, maskIndices_mask, maskIndices_mask, pairProduct_encode, product_map_map]
  rfl

theorem columnsW_mask {n : ℕ} (C F : Finset (Fin n)) :
    columnsW (mask C) (mask F) = WordList.encode ((columns C F).map colW) := by
  simp only [columnsW, pairsW_mask, maskIndices_mask, tagMap_encode, columns, List.map_append,
    WordList.encode_append, List.map_map]
  rfl

theorem constraintRowsW_mask {n : ℕ} (C F : Finset (Fin n)) :
    constraintRowsW (mask C) (mask F) = WordList.encode ((constraintRows C F).map rowW) := by
  simp only [constraintRowsW, pairsW_mask, maskIndices_mask, tagMap_encode, constraintRows,
    List.map_append, WordList.encode_append, List.map_map, List.map_cons, List.map_nil]
  rfl

theorem rowIdxW_mask {n : ℕ} (C F : Finset (Fin n)) :
    rowIdxW (mask C) (mask F) = WordList.encode ((rowList C F).map jrW) := by
  simp only [rowIdxW, constraintRowsW_mask, columnsW_mask, tagMap_encode, rowList,
    List.map_append, WordList.encode_append, List.map_map, List.map_cons, List.map_nil,
    List.append_assoc]
  rfl

theorem colIdxW_mask {n : ℕ} (C F : Finset (Fin n)) :
    colIdxW (mask C) (mask F) = WordList.encode ((colList C F).map scW) := by
  simp only [colIdxW, columnsW_mask, constraintRowsW_mask, rowIdxW_mask, tagMap_encode, colList,
    List.map_append, WordList.encode_append, List.map_map, List.append_assoc]
  rfl

noncomputable def pairsW_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => pairsW (f x) (g x)) := by
  exact pairProduct_computes (maskIndices_computes hf) (maskIndices_computes hg)

noncomputable def columnsW_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => columnsW (f x) (g x)) := by
  exact (tagMap_computes [false] (pairsW_computes hf hg)).append
    (tagMap_computes [true] (maskIndices_computes hg))

noncomputable def constraintRowsW_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => constraintRowsW (f x) (g x)) := by
  exact (((((tagMap_computes [false] (maskIndices_computes hf)).append
    (tagMap_computes [true, false] (pairsW_computes hf hg))).append
    (const_computes (WordList.encode [[true, true, false]]))).append
    (tagMap_computes [true, true, true, false] (maskIndices_computes hg))).append
    (tagMap_computes [true, true, true, true, false] (pairsW_computes hf hg))).append
    (tagMap_computes [true, true, true, true, true] (maskIndices_computes hg))

noncomputable def rowIdxW_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => rowIdxW (f x) (g x)) := by
  exact ((((tagMap_computes [false] (constraintRowsW_computes hf hg)).append
    (tagMap_computes [true, false] (columnsW_computes hf hg))).append
    (tagMap_computes [true, true, false] (columnsW_computes hf hg))).append
    (tagMap_computes [true, true, true, false] (constraintRowsW_computes hf hg))).append
    (const_computes (WordList.encode [[true, true, true, true]]))

noncomputable def colIdxW_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => colIdxW (f x) (g x)) := by
  exact ((tagMap_computes [false, false] (columnsW_computes hf hg)).append
    (tagMap_computes [false, true] (constraintRowsW_computes hf hg))).append
    (tagMap_computes [true] (rowIdxW_computes hf hg))

end KMeansLP.FieldMachines
