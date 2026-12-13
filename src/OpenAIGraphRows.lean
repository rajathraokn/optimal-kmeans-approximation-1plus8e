import OpenAIGraphLayout

namespace KMeansPhysicalCopies.GraphOutput
open KMeansRounding Finset OAI.MetricKMedian Binary Binary.Automatic

def rows (x : ExpandInput) : Table :=
  x.1.1.map fun h => x.1.1.map fun i => hasEdge (graphPairs (x.1.2,x.2),(i,h))

@[fun_prop] theorem rows_poly : Poly rows := by
  unfold rows
  apply Poly.list_map
  · apply Poly.list_map <;> fun_prop
  · fun_prop

theorem rows_flatten (x : ExpandInput) : (rows x).flatten = expanded x := rfl

theorem rows_eq {m Δ n : ℕ} {A : Finset (Copy (Fin m) Δ)}
    (e : Fin n ≃ ↥A) (g : SparseGraph.Graph n n) :
    rows ((List.range (m*Δ),List.ofFn (fun j => rankCopy (e j).val)),SparseGraph.ListOperation.view g) =
      List.ofFn fun h : Fin (m*Δ) => List.ofFn fun i : Fin (m*Δ) =>
        decide ((finProdFinEquiv.symm i,finProdFinEquiv.symm h) ∈ physicalEdges e g) := by
  have hr : List.range (m*Δ) = List.ofFn (fun i : Fin (m*Δ) => i.val) := by
    apply List.ext_getElem <;> simp
  simp only [rows,hr,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn; funext h
  apply congrArg List.ofFn; funext i
  apply Bool.eq_iff_iff.mpr
  rw [hasEdge_true,graphPairs_view,decide_eq_true_eq]
  have eq (a : Copy (Fin m) Δ) (k : Fin (m*Δ)) :
      rankCopy a = k.val ↔ a = finProdFinEquiv.symm k := by
    change (finProdFinEquiv a).val = k.val ↔ _
    rw [← Fin.ext_iff,Equiv.eq_symm_apply]
  constructor
  · rintro ⟨j,k,hj,hk,hm⟩
    rw [← (eq _ i).mp hj,← (eq _ h).mp hk]
    exact (physicalEdges_mem e g j k).mpr hm
  · intro hm
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hm
    obtain ⟨k,hk,he⟩ := mem_image.mp hj
    exact ⟨j,k,(eq _ i).mpr (congrArg Prod.fst he),(eq _ h).mpr (congrArg Prod.snd he),hk⟩

#print axioms rows_eq
end KMeansPhysicalCopies.GraphOutput
