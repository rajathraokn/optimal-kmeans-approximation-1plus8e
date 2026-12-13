import OpenAIGridNormalize
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective

variable {α : Type} [LinearOrder α] {n : ℕ}

def planCode (E : Finset α) (c : ℚ) (lin : List (Marked (Fin n) (α × ℚ)))
    (ts : List (Marked (Fin n) (Term α))) : PlanCode :=
  (c,lin.map (fun t => (tag t.mark,E.sort.idxOf t.item.1,t.item.2)),
    ts.map fun t => (tag t.mark,t.item.weight,t.item.shift,
      t.item.indices.map fun i => (E.sort.idxOf i,t.item.coeff i)))

def supported (E : Finset α) (J : RawObjective α (Fin n)) : Prop :=
  (∀ t ∈ J.linear,t.item.1 ∈ E) ∧ (∀ t ∈ J.squares,t.support ⊆ E)

theorem readAt (E : Finset α) (f : α → ℚ) (i : α) (hi : i ∈ E) :
    atRat (E.sort.map f) (E.sort.idxOf i) = f i := by
  have he : i ∈ E.sort := by simpa only [Finset.mem_sort] using hi
  have b := List.idxOf_lt_length_iff.mpr he
  simp [atRat,List.getElem?_map,List.getElem?_eq_getElem b,List.getElem_idxOf]

theorem normalize_exact (E : Finset α) (J : RawObjective α (Fin n)) (β q : Point α)
    (ok : supported E J) :
    normalizeRaw (E.sort.map (fun i => (⌊q i⌋₊:ℚ)),E.sort.map β) (rawCode E J) =
      planCode E (J.offset q) (J.slopes β) (J.terms β q) := by
  simp only [normalizeRaw,planCode,rawCode,RawObjective.offset,RawObjective.slopes,RawObjective.terms,
    List.map_map,Function.comp_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply congrArg (J.fixed + ·)
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [readAt E _ _ (ok.1 t ht)]
  · apply List.map_congr_left
    intro t ht
    rw [readAt E _ _ (ok.1 t ht)]
  · apply List.map_congr_left
    intro t ht
    simp only [normalizedSquare,numbers,statistic,List.map_map,Function.comp_def]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · rw [←sorted_sum]
      apply congrArg (fun r => t.g * r - t.center)
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      rw [readAt E _ _ (ok.2 t ht ((Finset.mem_sort _).mp hi))]
    · apply List.map_congr_left
      intro i hi
      rw [readAt E _ _ (ok.2 t ht ((Finset.mem_sort _).mp hi))]

theorem initial_scales {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
    (Δ : ℕ) (E : Finset (Id ι κ)) (m u : Id ι κ → ℚ) :
    scales (E.sort.map (truePoint Δ m u)) =
      (E.sort.map (fun i => (⌊(Δ:ℚ)*m i⌋₊:ℚ)),E.sort.map (weight u)) := by
  simp only [scales,truePoint,List.map_map,Function.comp_def,decide_eq_true_eq]
  rfl

#print axioms normalize_exact
#print axioms initial_scales
end
end KMeansLP.GridEncoding
