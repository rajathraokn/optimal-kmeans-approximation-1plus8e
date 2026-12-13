import OpenAIGridScore
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective

variable {α : Type} [LinearOrder α] {n : ℕ}

theorem score_exact (E : Finset α) (c : ℚ) (lin : List (Marked (Fin n) (α × ℚ)))
    (ts : List (Marked (Fin n) (Term α))) (u x : Point α)
    (hl : ∀ t ∈ lin,t.item.1 ∈ E) (hs : ∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ E) :
    score (E.sort.map u) (E.sort.map x) (planCode E c lin ts) =
      (aggregate u (markedBase c lin) (ts.map Marked.item)).eval x := by
  rw [eval_aggregate]
  simp only [score,planCode,actual,variance,markedBase,Quadratic.eval,List.map_nil,List.sum_nil,add_zero,
    List.map_map,Function.comp_def,pow_two]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (c + ·) ?_) ?_) ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [readAt E x _ (hl _ ht)]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    simp only [affineRow,affineValue,List.map_map,Function.comp_def]
    have eq : (t.item.indices.map fun i => t.item.coeff i * atRat (E.sort.map x) (E.sort.idxOf i)) =
        t.item.indices.map fun i => t.item.coeff i * x i := by
      apply List.map_congr_left
      intro i hi
      rw [readAt E x i (hs t ht i hi)]
    rw [eq]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    simp only [errorRow,KMeansChordObjective.error,List.map_map,Function.comp_def,pow_two]
    apply congrArg (t.item.weight * ·)
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    rw [readAt E x i (hs t ht i hi),readAt E u i (hs t ht i hi)]

theorem score_raw (E : Finset α) (J : RawObjective α (Fin n)) (β q u x : Point α)
    (ok : supported E J) :
    score (E.sort.map u) (E.sort.map x) (planCode E (J.offset q) (J.slopes β) (J.terms β q)) =
      (aggregate u (markedBase (J.offset q) (J.slopes β)) ((J.terms β q).map Marked.item)).eval x := by
  apply score_exact
  · simpa only [RawObjective.slopes,List.forall_mem_map] using ok.1
  · simp only [RawObjective.terms,List.forall_mem_map,statistic,Finset.mem_sort]
    exact fun t ht _ hi => ok.2 t ht hi

#print axioms score_raw
end
end KMeansLP.GridEncoding
