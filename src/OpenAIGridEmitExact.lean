import OpenAIGridRecords
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective KMeansSpecialStar
open KMeansFrozenStageA

variable {α : Type} [LinearOrder α] {n : ℕ}

theorem emit_ext (E : Finset α) (S : Finset (Fin n)) (D : α → Finset (Fin n))
    (q s y : Point α) (p : PlanCode) (a : Counts α (Fin n))
    (h : ∀ i ∈ E,emitRow (records E S D q s y p) (E.sort.idxOf i) = rowAt D a i) :
    emitRows (records E S D q s y p) = tableCode E D a := by
  let v := records E S D q s y p
  change (List.range (E.sort.map y).length).map (emitRow v) = E.sort.map _
  rw [List.length_map,sorted_positions,List.map_map]
  apply List.map_congr_left
  intro i hi
  exact h i ((Finset.mem_sort _).mp hi)

theorem emit_integral (E : Finset α) (S : Finset (Fin n)) (D : α → Finset (Fin n))
    (sub : ∀ i ∈ E,D i ⊆ S) (q s y : Point α) (p : PlanCode)
    (none : ∀ h : (movable (minusSet E s) (width (weight s) q) y).Nonempty,
      ¬(D ((movable (minusSet E s) (width (weight s) q) y).min' h)).Nonempty) :
    emitRows (records E S D q s y p) = tableCode E D (integralTable D (integralCount q y)) := by
  apply emit_ext
  intro i hi
  rw [record_at E S D q s y p i hi (sub i hi)]
  let F := movable (minusSet E s) (width (weight s) q) y
  have plain : plainRow (siteList (D i)) (q i) (y i) =
      rowAt D (integralTable D (integralCount q y)) i := plainRow_eq _ _ _
  by_cases h : (movable (minusSet E s) (width (weight s) q) y).Nonempty
  · rw [sorted_min F h]
    have he : F.min' h ∈ E :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (F.min'_mem h)).1).1
    by_cases same : i=F.min' h
    · have off := (siteList_empty (D i)).mpr (same.symm ▸ none h)
      simpa [off] using plain
    · have ne := (same_position E i _ hi he).not.mpr same
      simpa [ne] using plain
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa using plain

theorem emit_special (E : Finset α) (S : Finset (Fin n)) (D : α → Finset (Fin n))
    (sub : ∀ i ∈ E,D i ⊆ S) (q s y : Point α) (c : ℚ)
    (l : List (Marked (Fin n) (α × ℚ))) (ts : List (Marked (Fin n) (Term α)))
    (hl : ∀ t ∈ l,t.item.1 ∈ E) (ht : ∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ E)
    (h : (movable (minusSet E s) (width (weight s) q) y).Nonempty)
    (hd : (D ((movable (minusSet E s) (width (weight s) q) y).min' h)).Nonempty) :
    let box := width (weight s) q
    let e := (movable (minusSet E s) box y).min' h
    let ξ := y e / weight s e
    letI : NeZero (D e).card := ⟨(Finset.card_pos.mpr hd).ne'⟩
    let z := settle ξ (frozen ξ c (atoms e box y (l.map (freezeLinear (D e))) (ts.map (freezeSquare (D e)))))
    let W := labelledWindow (D e) (window (D e).card (length ξ (D e).card z.1) z.2.1)
    emitRows (records E S D q s y (planCode E c l ts)) =
      tableCode E D (specialTable D (integralCount q y) e ⌊q e⌋₊ W z.2.2) := by
  let box := width (weight s) q
  let F := movable (minusSet E s) box y
  let e := F.min' h
  have he : e ∈ E := (Finset.mem_filter.mp (Finset.mem_filter.mp (F.min'_mem h)).1).1
  let _ : NeZero (D e).card := ⟨(Finset.card_pos.mpr hd).ne'⟩
  let ξ := y e / weight s e
  apply emit_ext
  intro i hi
  rw [record_at E S D q s y _ i hi (sub i hi),sorted_min F h]
  by_cases same : i=e
  · subst i
    have nonempty : (siteList (D e)).isEmpty = false := Bool.eq_false_iff.mpr (fun z => (siteList_empty _).mp z hd)
    simp [e,F,box] at nonempty
    simp [e,F,box,nonempty]
    rw [windowChoice_exact E (D e) e he box y ξ c l ts hl ht]
    simp [rowAt,specialTable,e,F,box]
    exact cyclicRow_eq (D e) (q e) ξ _ _ _
  · have ne := (same_position E i e hi he).not.mpr same
    dsimp only [e,F,box] at same ne
    simp [F,box,ne,same,rowAt,specialTable]
    exact plainRow_eq (D i) (q i) (y i)

#print axioms emit_integral
#print axioms emit_special
end
end KMeansLP.GridEncoding
