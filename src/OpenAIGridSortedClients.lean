import OpenAIGridRawData
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

theorem sortedClients {n : ℕ} (C : Finset (Fin n)) :
    C.sort = List.ofFn (fun j => (enum C j : Fin n)) := by
  apply List.SortedLT.eq_of_mem_iff C.sortedLT_sort (List.sortedLT_ofFn_iff.mpr (C.orderEmbOfFin rfl).strictMono)
  intro x
  rw [Finset.mem_sort,List.mem_ofFn]
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := (enum C).surjective ⟨x,hx⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  · rintro ⟨j,rfl⟩
    exact (enum C j).property

theorem mapClients {β : Type} (x : Instance) (h M : ℚ) (f : GeometryData → ℕ → β) (g : Fin x.I.n → β)
    (eq : ∀ j : Fin x.I.clients.card, f (encodedGeometry x h M) j = g (enum x.I.clients j)) :
    (List.range (encodedGeometry x h M).2.length).map (f (encodedGeometry x h M)) =
      x.I.clients.sort.map g := by
  rw [sortedClients,List.map_ofFn]
  apply List.ext_getElem
  · simp [encodedGeometry,SparseGraph.ListOperation.setView]
    rfl
  · intro i h1 h2
    have hi : i < x.I.clients.card := by simpa only [List.length_ofFn] using h2
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact eq ⟨i,hi⟩

#print axioms mapClients
end
end KMeansLP.GridEncoding
