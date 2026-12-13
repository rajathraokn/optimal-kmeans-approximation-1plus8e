import OpenAIGridFreeze
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansSpecialStar KMeansSpecialStar.BinarySettlement KMeansFrozenStageA KMeansChordObjective KMeansLinkedGrid

theorem siteList_range {n} (D : Finset (Fin n)) :
    List.range (siteList D).length = List.ofFn (Fin.val : Fin D.card → ℕ) := by
  apply List.ext_getElem
  · simp [siteList]
  · intro i _ _
    rw [List.getElem_range,List.getElem_ofFn]

theorem windowChoice_exact {α : Type} [LinearOrder α] {n} (E : Finset α) (D : Finset (Fin n))
    [NeZero D.card] (e : α) (he : e ∈ E) (u y : Point α) (ξ c : ℚ)
    (l : List (Marked (Fin n) (α × ℚ))) (ts : List (Marked (Fin n) (Term α)))
    (hl : ∀ t ∈ l,t.item.1 ∈ E) (ht : ∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ E) :
    let a := settle ξ (frozen ξ c (atoms e u y (l.map (freezeLinear D)) (ts.map (freezeSquare D))))
    windowChoice (siteList D,ξ,(E.sort.idxOf e,u e,E.sort.map y),planCode E c l ts) =
      (a.1,a.2.1.val,a.2.2) := by
  dsimp only
  rw [←frozen_exact]
  simp only [windowChoice,sparseOut,planCode,frozenInput,siteList_range,freezeLists,atoms,
    List.map_append,List.map_map,Function.comp_def]
  apply congrArg frozenOut
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro t h
    exact frozen_linear E D e he u y t (hl t h)
  · apply List.map_congr_left
    intro t h
    exact frozen_square E D e he u y t (ht t h)

#print axioms windowChoice_exact
end
end KMeansLP.GridEncoding
