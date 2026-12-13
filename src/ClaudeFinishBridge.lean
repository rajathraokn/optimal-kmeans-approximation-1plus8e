import ClaudeFinishMachine
import ClaudeGuessBridge
import RandomizedAlgorithm

/-!
# The finishing word of the coded answers

Project Lean 4.20.1. `ClaudeFinishSource` is compiled from the same source on this toolchain and
on OpenAI's pinned Lean 4.34.1.

* Distances: `ratOf` reads the item of a rational `q` as `q` (`ratOf_itemOf`), so the distances of
  the instance word are the distances (`distRep_encode`); `minQ_spec`, `minQ_sort`: `minQ` is the
  least entry, the minimum of the image.
* Masks: `mOfFn_mask` and its corollaries give the mask of the union, difference, erasure,
  insertion, filter, list and image; `idxs_mask` lists a set in the order of `Finset.sort`.
* `cheapW_map`: `cheapW` is `cheapest`; `costW_mask`: `costW` is `rationalCost`.
* `eraseW_mask`, `isoW_mask`, `chooseW_mask`: the operations of `rationalChoices`;
  `localW_mask`, `atPrefixW_mask`, `candW_mask`: those of `Using`.
* `padW_mask`, `selW_mask`, `validW_mask`, `lookupW_mask`: `orderedPad`, `restrictedSelection`,
  `validCenters`, `tableAnswer`.
* `rawW_encode`, `exactW_encode`: `qRaw` and `qExact` on the instance word.
* `finishWord_answers` (**first theorem**): on every instance, every depth `t`, allowance `c` and
  nonempty answer list, `finishWord t c` of the word list of the coded answers
  `pairWord (queryCode I G) (mask A)` is the mask of `finishTable I.d I.clients I.facilities I.k t c
  answers`.
* `finish_frame`: the finishing clause of `FrameRun` and `StateFrameRun` in their exact form, for
  `codeG = queryCode I`, `codeF = mask` and `finishOf xs = finishWord t c (listWord (xs.map
  (fun p => pairWord p.1 p.2)))`.
-/

namespace KMeansRuntime.Finish
open KMeansRuntime.Format KMeansRuntime.Hard KMeansRuntime.Guess KMeansHistory

/-- The decidable equality of the sites that the project's definitions use: the one of their
order. It is the local instance of this file, so that the sets written here are the project's. -/
abbrev siteDecEq (n : ℕ) : DecidableEq (Fin n) := fun a b => LinearOrder.toDecidableEq a b

attribute [local instance 2000] siteDecEq

/-! ## The least entry of a list -/

theorem foldl_min_spec : ∀ (l : List ℚ) (a : ℚ), l.foldl min a ≤ a ∧
    (∀ x ∈ l, l.foldl min a ≤ x) ∧ (l.foldl min a = a ∨ l.foldl min a ∈ l)
  | [], a => by simp
  | x :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_min_spec l (min a x)
    rw [List.foldl_cons]
    refine ⟨h1.trans (min_le_left a x), ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1.trans (min_le_right a y)
      · exact h2 y hy
    · rcases h3 with h3 | h3
      · rcases min_choice a x with hm | hm
        · exact Or.inl (h3.trans hm)
        · exact Or.inr (List.mem_cons.mpr (Or.inl (h3.trans hm)))
      · exact Or.inr (List.mem_cons_of_mem _ h3)

/-- On a nonempty list, `minQ` is an entry below every entry. -/
theorem minQ_spec (l : List ℚ) (hl : l ≠ []) : minQ l ∈ l ∧ ∀ x ∈ l, minQ l ≤ x := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨h1, h2, h3⟩ := foldl_min_spec (a :: l') a
  refine ⟨?_, h2⟩
  rcases h3 with h3 | h3
  · rw [minQ, List.head?_cons, Option.getD_some, h3]
    exact List.mem_cons_self
  · exact h3

#print axioms foldl_min_spec
#print axioms minQ_spec

/-! ## Masks -/

section Masks
variable {n : ℕ}

theorem length_mask (S : Finset (Fin n)) : (mask S).length = n := by simp [mask]

theorem bit_mask (S : Finset (Fin n)) (i : Fin n) : bit (mask S) i.val = true ↔ i ∈ S := by
  simp [bit, mask, i.isLt]

theorem bit_mask_false (S : Finset (Fin n)) (i : Fin n) :
    bit (mask S) i.val = false ↔ i ∉ S := by
  rw [← bit_mask S i]
  simp

theorem length_mOfFn (p : ℕ → Bool) : (mOfFn n p).length = n := by simp [mOfFn]

private theorem bit_mOfFn_explicit (p : ℕ → Bool) (i : ℕ) (h : i < n) : bit (mOfFn n p) i = p i := by
  simp [bit, mOfFn, h]

theorem eq_mask {l : List Bool} {S : Finset (Fin n)} (hl : l.length = n)
    (h : ∀ i : Fin n, bit l i.val = true ↔ i ∈ S) : l = mask S := by
  apply List.ext_getElem (by rw [hl, length_mask])
  intro i h1 h2
  have hi : i < n := hl ▸ h1
  have hb := h ⟨i, hi⟩
  simp only [bit, List.getElem?_eq_getElem h1, Option.getD_some] at hb
  simp only [mask, List.getElem_ofFn]
  rw [Bool.eq_iff_iff, hb]
  simp

theorem mOfFn_mask (p : ℕ → Bool) (S : Finset (Fin n))
    (h : ∀ i : Fin n, p i.val = true ↔ i ∈ S) : mOfFn n p = mask S :=
  eq_mask (length_mOfFn p) (fun i => by rw [bit_mOfFn_explicit p i.val i.isLt]; exact h i)

theorem mask_empty : mOfFn n (fun _ => false) = mask (∅ : Finset (Fin n)) :=
  mOfFn_mask _ _ (fun i => by simp)

theorem mask_inj {S T : Finset (Fin n)} (h : mask S = mask T) : S = T := by
  rw [← readMask_mask S, h, readMask_mask]

theorem beq_mask (S T : Finset (Fin n)) : (mask S == mask T) = decide (S = T) := by
  by_cases h : S = T
  · subst h; simp
  · have h' : mask S ≠ mask T := fun e => h (mask_inj e)
    simp [h, h']

theorem mUnion_mask [DecidableEq (Fin n)] (S T : Finset (Fin n)) :
    mUnion n (mask S) (mask T) = mask (S ∪ T) :=
  mOfFn_mask _ _ (fun i => by simp [Bool.or_eq_true, bit_mask, Finset.mem_union])

theorem mDiff_mask [DecidableEq (Fin n)] (S T : Finset (Fin n)) :
    mDiff n (mask S) (mask T) = mask (S \ T) :=
  mOfFn_mask _ _ (fun i => by simp [bit_mask, bit_mask_false, Finset.mem_sdiff])

theorem mErase_mask [DecidableEq (Fin n)] (S : Finset (Fin n)) (j : Fin n) :
    mErase n (mask S) j.val = mask (S.erase j) :=
  mOfFn_mask _ _ (fun i => by
    simp only [Bool.and_eq_true, bit_mask, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      Finset.mem_erase, Fin.val_inj]
    tauto)

theorem mInsert_mask [DecidableEq (Fin n)] (S : Finset (Fin n)) (j : Fin n) :
    mInsert n (mask S) j.val = mask (insert j S) :=
  mOfFn_mask _ _ (fun i => by
    simp only [Bool.or_eq_true, bit_mask, beq_iff_eq, Finset.mem_insert, Fin.val_inj]
    tauto)

theorem mFilter_mask (S : Finset (Fin n)) (p : ℕ → Bool) (q : Fin n → Prop) [DecidablePred q]
    (h : ∀ i : Fin n, p i.val = true ↔ q i) : mFilter n (mask S) p = mask (S.filter q) :=
  mOfFn_mask _ _ (fun i => by simp only [Bool.and_eq_true, bit_mask, h, Finset.mem_filter])

theorem mOfList_mask [DecidableEq (Fin n)] (l : List (Fin n)) :
    mOfList n (l.map Fin.val) = mask l.toFinset :=
  mOfFn_mask _ _ (fun i => by simp [List.mem_toFinset, Fin.val_inj])

/-- The set sites of a mask, in increasing order, are the sorted elements of the set. -/
theorem idxs_mask (S : Finset (Fin n)) : idxs (mask S) = (S.sort (· ≤ ·)).map Fin.val := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact List.pairwise_lt_range.sublist List.filter_sublist
  · exact (Finset.sortedLT_sort S).pairwise.map Fin.val (fun a b h => h)
  · intro v
    simp only [idxs, List.mem_filter, List.mem_range, length_mask, List.mem_map, Finset.mem_sort]
    constructor
    · rintro ⟨hv, hb⟩
      exact ⟨⟨v, hv⟩, (bit_mask S ⟨v, hv⟩).mp hb, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, (bit_mask S i).mpr hi⟩

theorem mImage_mask [DecidableEq (Fin n)] (S : Finset (Fin n)) (f : ℕ → ℕ) (g : Fin n → Fin n)
    (hf : ∀ x : Fin n, f x.val = (g x).val) :
    mImage n (idxs (mask S)) f = mask (S.image g) :=
  mOfFn_mask _ _ (fun j => by
    rw [idxs_mask]
    simp only [List.any_eq_true, List.mem_map, Finset.mem_sort, beq_iff_eq, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, he⟩
      exact ⟨a, ha, Fin.ext (by rw [← hf a, he])⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.val, ⟨a, ha, rfl⟩, hf a⟩)

theorem mCard_mask (S : Finset (Fin n)) : mCard (mask S) = S.card := by
  rw [mCard, idxs_mask, List.length_map, Finset.length_sort]

theorem isEmpty_mask (S : Finset (Fin n)) : (idxs (mask S)).isEmpty = !decide S.Nonempty := by
  rw [idxs_mask]
  by_cases h : S.Nonempty
  · have hc : (S.sort (· ≤ ·)).length ≠ 0 := by
      rw [Finset.length_sort]; exact Finset.card_ne_zero.mpr h
    cases hl : S.sort (· ≤ ·) with
    | nil => rw [hl] at hc; exact absurd rfl hc
    | cons a l => simp [h]
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst he
    simp

theorem mSubset_mask (S T : Finset (Fin n)) : mSubset (mask S) (mask T) = decide (S ⊆ T) := by
  rw [mSubset, idxs_mask, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  simp only [List.mem_map, Finset.mem_sort, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, bit_mask]
  rfl

#print axioms length_mask
#print axioms bit_mask
#print axioms mOfFn_mask
#print axioms mask_empty
#print axioms beq_mask
#print axioms mUnion_mask
#print axioms mDiff_mask
#print axioms mErase_mask
#print axioms mInsert_mask
#print axioms mFilter_mask
#print axioms mOfList_mask
#print axioms idxs_mask
#print axioms mImage_mask
#print axioms mCard_mask
#print axioms isEmpty_mask
#print axioms mSubset_mask

end Masks

/-! ## Cheapest elements and costs -/

/-- `cheapW` is `cheapest` on the prices. -/
theorem cheapW_map {σ τ : Type} (pw : τ → ℚ) (p : σ → ℚ) (f : σ → τ) :
    ∀ xs : List σ, (∀ a ∈ xs, pw (f a) = p a) →
      cheapW pw (xs.map f) = (cheapest p xs).map f
  | [], _ => rfl
  | a :: xs, h => by
    have ih := cheapW_map pw p f xs (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.map_cons, cheapW, ih, cheapest]
    cases hc : cheapest p xs with
    | none => rfl
    | some b =>
      have hb := (cheapest_spec p xs b hc).1
      rw [Option.map_some]
      dsimp only
      rw [h a List.mem_cons_self, h b (List.mem_cons_of_mem _ hb)]
      by_cases hab : p a ≤ p b
      · simp [hab]
      · simp [hab]

section Costs
variable {n : ℕ}

/-- The cheapest set site of a mask. -/
theorem cheapW_mask (S : Finset (Fin n)) (pw : ℕ → ℚ) (p : Fin n → ℚ)
    (h : ∀ a ∈ S, pw a.val = p a) :
    cheapW pw (idxs (mask S)) = (cheapest p (S.sort (· ≤ ·))).map Fin.val := by
  rw [idxs_mask]
  exact cheapW_map pw p Fin.val _ (fun a ha => h a ((Finset.mem_sort _).mp ha))

theorem pickW_mask (S : Finset (Fin n)) (pw : ℕ → ℚ) (p : Fin n → ℚ)
    (h : ∀ a ∈ S, pw a.val = p a) (fb : Fin n) :
    pickW (mask S) pw fb.val = (sortedPick S p fb).val := by
  rw [pickW, cheapW_mask S pw p h, sortedPick]
  cases cheapest p (S.sort (· ≤ ·)) <;> rfl

/-- The cheapest element of a nonempty set. -/
theorem cheapest_some (S : Finset (Fin n)) (p : Fin n → ℚ) (hS : S.Nonempty) :
    ∃ u, cheapest p (S.sort (· ≤ ·)) = some u := by
  cases hc : cheapest p (S.sort (· ≤ ·)) with
  | none =>
    have := (cheapest_none_iff p _).mp hc
    have hl : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
    rw [this] at hl
    exact absurd hl.symm (Finset.card_ne_zero.mpr hS)
  | some u => exact ⟨u, rfl⟩

/-- The least price over the sorted elements of a nonempty set is the minimum of its image. -/
theorem minQ_sort (S : Finset (Fin n)) (hS : S.Nonempty) (p : Fin n → ℚ) :
    minQ ((S.sort (· ≤ ·)).map p) = (S.image p).min' (hS.image _) := by
  have hne : (S.sort (· ≤ ·)).map p ≠ [] := by
    intro h0
    have hl : ((S.sort (· ≤ ·)).map p).length = S.card := by
      rw [List.length_map, Finset.length_sort]
    rw [h0] at hl
    exact Finset.card_ne_zero.mpr hS hl.symm
  obtain ⟨hmem, hle⟩ := minQ_spec _ hne
  obtain ⟨u, hu, hpu⟩ := List.mem_map.mp hmem
  have hu' : u ∈ S := (Finset.mem_sort _).mp hu
  apply le_antisymm
  · apply Finset.le_min'
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hle _ (List.mem_map.mpr ⟨v, (Finset.mem_sort _).mpr hv, rfl⟩)
  · rw [← hpu]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem p hu')

/-- The distances `d` are read by `dw` on the sites. -/
def DistRep (d : Fin n → Fin n → ℚ) (dw : ℕ → ℕ → ℚ) : Prop :=
  ∀ a b : Fin n, dw a.val b.val = d a b

/-- **`costW` is `rationalCost`.** -/
theorem costW_mask {d : Fin n → Fin n → ℚ} {dw : ℕ → ℕ → ℚ} (hd : DistRep d dw)
    (C S : Finset (Fin n)) : costW dw (mask C) (mask S) = rationalCost d C S := by
  rw [costW, isEmpty_mask, rationalCost]
  by_cases hS : S.Nonempty
  · rw [dite_eq_left hS]
    simp only [hS, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    have h2 := List.sum_toFinset (fun j => ((S.image (d j)).min' (hS.image _)) ^ 2)
      (Finset.sort_nodup C (· ≤ ·))
    rw [Finset.sort_toFinset] at h2
    rw [h2, idxs_mask C, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    rw [Function.comp_apply, idxs_mask S, List.map_map]
    have hf : (dw j.val ∘ Fin.val) = d j := funext (fun b => hd j b)
    rw [hf, minQ_sort S hS]
  · rw [dite_eq_right hS]
    simp only [hS, decide_false, Bool.not_false, ite_true]

#print axioms cheapW_map
#print axioms cheapW_mask
#print axioms pickW_mask
#print axioms cheapest_some
#print axioms minQ_sort
#print axioms costW_mask

end Costs

/-! ## The operations of `rationalChoices` -/

section Choices
variable {n : ℕ}

/-- On a nonempty set, the picked site does not depend on the fallbacks. -/
theorem pickW_mask_of_nonempty (S : Finset (Fin n)) (hS : S.Nonempty) (pw : ℕ → ℚ)
    (p : Fin n → ℚ) (h : ∀ a ∈ S, pw a.val = p a) (fb : ℕ) (fb' : Fin n) :
    pickW (mask S) pw fb = (sortedPick S p fb').val := by
  obtain ⟨u, hu⟩ := cheapest_some S p hS
  rw [pickW, cheapW_mask S pw p h, sortedPick, hu]
  rfl

theorem eraseW_mask {d : Fin n → Fin n → ℚ} {dw : ℕ → ℕ → ℚ} (hd : DistRep d dw)
    (C T : Finset (Fin n)) : eraseW n dw (mask C) (mask T) = mask (qErase d C T) := by
  unfold eraseW qErase
  by_cases hT : T.Nonempty
  · rw [dite_eq_left hT]
    have hne : idxs (mask T) ≠ [] := by
      intro h0
      have := isEmpty_mask T
      rw [h0] at this
      simp [hT] at this
    obtain ⟨i0, l, hl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl]
    dsimp only
    rw [pickW_mask_of_nonempty T hT _ (fun i => rationalCost d C (T.erase i))
      (fun a _ => by rw [mErase_mask]; exact costW_mask hd C _) i0 (T.min' hT), mErase_mask]
  · rw [dite_eq_right hT]
    have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    subst he
    have h0 : idxs (mask (∅ : Finset (Fin n))) = [] := by
      rw [idxs_mask]; simp
    rw [h0]

theorem isoW_mask {d : Fin n → Fin n → ℚ} {dw : ℕ → ℕ → ℚ} (hd : DistRep d dw)
    (T : Finset (Fin n)) (i : Fin n) : isoW n dw (mask T) i.val = qIsolation d T i := by
  unfold isoW qIsolation
  rw [mErase_mask, isEmpty_mask]
  by_cases h : (T.erase i).Nonempty
  · rw [dite_eq_left h]
    simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [idxs_mask, List.map_map]
    have hf : (dw i.val ∘ Fin.val) = d i := funext (fun b => hd i b)
    rw [hf, minQ_sort _ h]
  · rw [dite_eq_right h]
    simp only [h, decide_false, Bool.not_false, ite_true]

theorem chooseW_mask {d : Fin n → Fin n → ℚ} {dw : ℕ → ℕ → ℚ} (hd : DistRep d dw)
    (C F V T : Finset (Fin n)) (i : Fin n) :
    chooseW n dw (mask C) (mask F) (mask V) (mask T) i.val = (qChoose d C F V T i).val := by
  unfold chooseW qChoose
  dsimp only
  rw [isoW_mask hd,
    mFilter_mask F _ (fun f => 12 * d i f < qIsolation d T i) (fun g => by
      rw [hd]; simp),
    mFilter_mask C _ (fun j => 3 * d i j < qIsolation d T i) (fun g => by
      rw [hd]; simp)]
  refine pickW_mask _ _ _ ?_ i
  intro a _
  rw [mInsert_mask]
  exact costW_mask hd _ _

#print axioms pickW_mask_of_nonempty
#print axioms eraseW_mask
#print axioms isoW_mask
#print axioms chooseW_mask

/-! ## The candidates of `Using` -/

theorem localW_mask {d : Fin n → Fin n → ℚ} {dw : ℕ → ℕ → ℚ} (hd : DistRep d dw)
    (C F T U V : Finset (Fin n)) :
    localW n dw (mask C) (mask F) (mask T) (mask U) (mask V) =
      mask (KMeansBudget.Using.localOutput (rationalChoices d) C F T U V) := by
  unfold localW KMeansBudget.Using.localOutput
  rw [mDiff_mask, mImage_mask _ _ ((rationalChoices d).choose C F V T)
    (fun x => chooseW_mask hd C F V T x), mUnion_mask]

theorem atPrefixW_mask {d : Fin n → Fin n → ℚ} {dw : ℕ → ℕ → ℚ} (hd : DistRep d dw)
    (C F T : Finset (Fin n)) (t : ℕ) :
    atPrefixW n dw (mask C) (mask F) (mask T) t =
      (KMeansBudget.Using.atPrefix (rationalChoices d) C F T t).map mask := by
  have he : ∀ S : Finset (Fin n), (rationalChoices d).enum S = S.sort (· ≤ ·) := fun _ => rfl
  unfold atPrefixW KMeansBudget.Using.atPrefix
  rw [List.map_cons, idxs_mask T, idxs_mask F, guessList_map, guessList_map, pairList_map,
    List.map_map, List.map_map, he, he, guessList_eq, guessList_eq, product_eq_pairList]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply]
  rw [mOfList_mask, mOfList_mask, localW_mask hd]

theorem candW_mask {d : Fin n → Fin n → ℚ} {dw : ℕ → ℕ → ℚ} (hd : DistRep d dw)
    (C F : Finset (Fin n)) (t : ℕ) :
    ∀ (s : ℕ) (T : Finset (Fin n)), candW n dw (mask C) (mask F) t s (mask T) =
      (KMeansBudget.Using.candidates (rationalChoices d) C F T t s).map mask
  | 0, T => by
    rw [candW, KMeansBudget.Using.candidates, atPrefixW_mask hd]
  | s + 1, T => by
    rw [candW, KMeansBudget.Using.candidates, List.map_append, atPrefixW_mask hd,
      eraseW_mask hd, candW_mask hd C F t s]
    rfl

#print axioms localW_mask
#print axioms atPrefixW_mask
#print axioms candW_mask

end Choices

/-! ## Padding, restricted selection, validity and the answer table -/

section Table
variable {n : ℕ}

theorem padW_mask (F S : Finset (Fin n)) (k : ℕ) :
    padW n (mask F) (mask S) k = mask (orderedPad F S k) := by
  unfold padW orderedPad
  rw [mDiff_mask, idxs_mask, mCard_mask, ← List.map_take, mOfList_mask, mUnion_mask]

theorem selW_mask (C G : Finset (Fin n)) (k : ℕ) (sel : Finset (Fin n) → Finset (Fin n)) :
    selW n (mask C) (mask G) k (mask (sel G)) = mask (restrictedSelection C G k sel) := by
  unfold selW restrictedSelection
  rw [mCard_mask, mSubset_mask, mCard_mask]
  by_cases h1 : G.card ≤ k
  · simp [h1]
  · by_cases h2 : C ⊆ G ∧ C.card ≤ k
    · simp [h1, h2, padW_mask]
    · have h2' : ¬ (C ⊆ G ∧ C.card ≤ k) := h2
      simp only [h1, decide_false, Bool.false_eq_true, ite_false]
      rw [ite_eq_right h2]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [ite_eq_right h2']

theorem validW_mask (F S : Finset (Fin n)) (k : ℕ) :
    validW (mask F) k (mask S) = validCenters F k S := by
  unfold validW validCenters
  rw [isEmpty_mask, mSubset_mask, mCard_mask]
  simp only [Bool.not_not, Bool.decide_and, Bool.and_assoc]

theorem lookupW_mask (z : Finset (Fin n)) :
    ∀ answers : List (Finset (Fin n) × Finset (Fin n)),
      lookupW (mask z) (answers.map (fun p => (mask p.1, mask p.2))) =
        (tableAnswer z answers).map mask
  | [] => rfl
  | p :: rest => by
    rw [List.map_cons, lookupW, tableAnswer]
    dsimp only
    rw [beq_mask]
    by_cases h : p.1 = z
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      exact lookupW_mask z rest

#print axioms padW_mask
#print axioms selW_mask
#print axioms validW_mask
#print axioms lookupW_mask

end Table

/-! ## The instance word -/

section Instance

theorem qmask_eq {n : ℕ} (S : Finset (Fin n)) : KMeansLP.QueryInput.mask S = mask S := rfl

/-- The rational of the item of `q` is `q`. -/
theorem ratOf_itemOf (q : ℚ) : ratOf (itemOf q) = q := by
  rw [ratOf, itemOf, firstWord_pairWord, restWord_pairWord, signedValue_num, bitsValue_encodeNat,
    Rat.mkRat_self]

/-- The distance items of the instance word are the distances. -/
theorem distRep_encode (I : MetricInput) :
    DistRep I.d (fun a b => ratOf (distAt I.encode a b)) := by
  intro a b
  dsimp only
  rw [distAt_encode I a b.val b.isLt, ratOf_itemOf]

/-- The readers of `ClaudeHardWord` on a query code. -/
theorem readers_queryCode (I : MetricInput) (G : Finset (Fin I.n)) :
    metricWord (queryCode I G) = I.encode ∧
    budgetWord (queryCode I G) = Computability.encodeNat I.k ∧
      clientWord (queryCode I G) = mask I.clients ∧
      facilityWord (queryCode I G) = mask I.facilities ∧
      restrictionWord (queryCode I G) = mask G := by
  have hr : restrictionWord (queryCode I G) = KMeansLP.QueryInput.mask G := by
    rw [restrictionWord, queryCode, restWord_pairWord]
  have hm : metricWord (queryCode I G) = I.encode := by
    rw [metricWord, queryCode, firstWord_pairWord]
  have hb : bodyWord (queryCode I G) = KMeansLP.QueryInput.mask I.clients ++
      (KMeansLP.QueryInput.mask I.facilities ++
        ((KMeansLP.QueryBridge.tableOf I).matrix.map KMeansLP.QueryInput.rowEncoding).flatten) := by
    rw [bodyWord, hm, encode_pairWord, restWord_pairWord, restWord_pairWord]
  have hl : (KMeansLP.QueryInput.mask G).length = (KMeansLP.QueryInput.mask I.clients).length := by
    rw [KMeansLP.QueryInput.mask_length, KMeansLP.QueryInput.mask_length]
  have hl' : (KMeansLP.QueryInput.mask G).length =
      (KMeansLP.QueryInput.mask I.facilities).length := by
    rw [KMeansLP.QueryInput.mask_length, KMeansLP.QueryInput.mask_length]
  refine ⟨hm, ?_, ?_, ?_, hr⟩
  · rw [budgetWord, hm, encode_pairWord, restWord_pairWord, firstWord_pairWord]
  · rw [clientWord, hr, hb, takeWord, restWord_pairWord, firstWord_pairWord, hl]
    exact List.take_left' rfl
  · rw [facilityWord, hr, hb, dropWord, restWord_pairWord, firstWord_pairWord, hl,
      List.drop_left' rfl, takeWord, restWord_pairWord, firstWord_pairWord, hl']
    exact List.take_left' rfl

/-- The restricted solver of the collected answers: `restrictedSelection` with the answer of the
table, the empty set if there is none. -/
def tableSolve (I : MetricInput) (answers : List (Finset (Fin I.n) × Finset (Fin I.n)))
    (G : Finset (Fin I.n)) : Finset (Fin I.n) :=
  restrictedSelection I.clients G I.k (fun z => (tableAnswer z answers).getD ∅)

/-- **`rawW` is `qRaw`** on the instance word, with the restricted solver of the answers. -/
theorem rawW_encode (I : MetricInput) (t s : ℕ)
    (answers : List (Finset (Fin I.n) × Finset (Fin I.n))) :
    rawW I.n (fun a b => ratOf (distAt I.encode a b)) (mask I.clients) I.k t s
        (answers.map (fun p => (mask p.1, mask p.2))) I.encode =
      (qRaw I.d I.clients I.facilities (tableSolve I answers) t s).map mask := by
  have ha : alphabetOf I.encode = (I.facilities.sort (· ≤ ·) ×ˢ I.facilities.sort (· ≤ ·)).map
      (fun p => (p.1.val, p.2.val)) := by
    rw [alphabetOf, facList_sorted I _ (Finset.sortedLT_sort _).pairwise (fun _ => Finset.mem_sort _),
      pairList_map, product_eq_pairList]
  unfold rawW qRaw
  dsimp only
  rw [ha, guessList_map, guessList_eq, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr (fun w _ => ?_)
  have hm : maskOf I.encode (w.map (fun p => (p.1.val, p.2.val))) =
      mask (qRestricted I.d I.facilities w) := maskOf_encode I w
  rw [hm, isEmpty_mask]
  by_cases hG : (qRestricted I.d I.facilities w).Nonempty
  · simp only [hG, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [lookupW_mask, mask_empty, Option.getD_map,
      selW_mask I.clients _ I.k (fun z => (tableAnswer z answers).getD ∅),
      candW_mask (distRep_encode I)]
    rfl
  · simp only [hG, decide_false, Bool.not_false, ite_true, ite_false, List.map_nil]

/-- **`exactW` is `qExact`** on the instance word, with the restricted solver of the answers. -/
theorem exactW_encode (I : MetricInput) (t s : ℕ)
    (answers : List (Finset (Fin I.n) × Finset (Fin I.n))) :
    exactW I.n (fun a b => ratOf (distAt I.encode a b)) (mask I.clients) (mask I.facilities) I.k
        t s (answers.map (fun p => (mask p.1, mask p.2))) I.encode =
      mask (qExact I.d I.clients I.facilities (tableSolve I answers) I.k t s) := by
  unfold exactW qExact
  rw [rawW_encode, List.filter_map]
  have hv : (validW (mask I.facilities) I.k ∘ mask) = validCenters I.facilities I.k := by
    funext S
    exact validW_mask I.facilities S I.k
  rw [hv, cheapW_map (costW (fun a b => ratOf (distAt I.encode a b)) (mask I.clients))
    (rationalCost I.d I.clients) mask _ (fun S _ => costW_mask (distRep_encode I) _ _)]
  cases cheapest (rationalCost I.d I.clients)
      ((qRaw I.d I.clients I.facilities (tableSolve I answers) t s).filter
        (validCenters I.facilities I.k)) with
  | none => exact mask_empty
  | some S => exact padW_mask _ _ _

#print axioms ratOf_itemOf
#print axioms distRep_encode
#print axioms readers_queryCode
#print axioms rawW_encode
#print axioms exactW_encode

end Instance

/-! ## The word list of the coded answers -/

-- These three decoding lemmas come from the word machine on Lean 4.34.
#print axioms length_le_listWord
#print axioms itemsFuel_listWord
#print axioms itemsW_listWord

/-- **The finishing word of the coded answers.** On every instance, for every depth `t`, allowance
`c` and nonempty list of answers, `finishWord t c` maps the word list of the coded answers
`pairWord (queryCode I G) (mask A)` to the mask of the project's finishing table. -/
theorem finishWord_answers (I : MetricInput) (t c : ℕ)
    (answers : List (Finset (Fin I.n) × Finset (Fin I.n))) (h : answers ≠ []) :
    finishWord t c (listWord (answers.map (fun p => pairWord (queryCode I p.1) (mask p.2)))) =
      mask (finishTable I.d I.clients I.facilities I.k t c answers) := by
  obtain ⟨p0, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  obtain ⟨hm, hk, hc, hf, hr⟩ := readers_queryCode I p0.1
  have hans : ((p0 :: rest).map (fun p => pairWord (queryCode I p.1) (mask p.2))).map
      (fun x => (restrictionWord (firstWord x), restWord x)) =
      (p0 :: rest).map (fun p => (mask p.1, mask p.2)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, firstWord_pairWord, restWord_pairWord,
      (readers_queryCode I p.1).2.2.2.2]
  unfold finishWord
  rw [itemsW_listWord]
  dsimp only
  rw [hans]
  simp only [List.map_cons, List.head?_cons, Option.getD_some, firstWord_pairWord]
  rw [hm, hk, hc, hf, hr, bitsValue_encodeNat, length_mask]
  exact exactW_encode I t c (p0 :: rest)

#print axioms finishWord_answers

/-- The finishing map on the coded answers: `finishWord t c` of the word list of the pairs. On
Lean 4.34.1 this is `fun xs => finM (WordList.encode (xs.map pairBits))` for a machine computing
`finishWord t c`. -/
def finishOf (t c : ℕ) (xs : List (List Bool × List Bool)) : List Bool :=
  finishWord t c (listWord (xs.map (fun p => pairWord p.1 p.2)))

/-- **The finishing clause of `FrameRun` and `StateFrameRun`**, in their exact form, for the query
code `queryCode I`, the answer code `mask` and the finishing map `finishOf A.depth (allowance)`. -/
theorem finish_frame {ε : ℝ} (A : KMeansPhysicalCopies.RandomAccuracy ε) (I : MetricInput) :
    ∀ answers : List (Finset (Fin I.n) × Finset (Fin I.n)), answers ≠ [] →
      finishOf A.depth (A.plan.schedule.allowance A.plan.error)
          (answers.map (fun p => (queryCode I p.1, mask p.2))) =
        mask (finishTable I.d I.clients I.facilities I.k A.depth
          (A.plan.schedule.allowance A.plan.error) answers) := by
  intro answers h
  rw [finishOf, List.map_map]
  exact finishWord_answers I _ _ answers h

#print axioms finish_frame

end KMeansRuntime.Finish
