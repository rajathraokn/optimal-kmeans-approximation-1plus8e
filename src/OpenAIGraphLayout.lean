import OpenAIExpandedGraph

namespace KMeansPhysicalCopies.GraphOutput
open KMeansRounding KMeansRuntime.Branch KMeansRuntime.Layout OAI.MetricKMedian

def copies (m Δ : ℕ) : List (Copy (Fin m) Δ) :=
  (List.ofFn fun f : Fin m => List.ofFn fun j : Fin Δ => (f,j)).flatten

def rankCopy {m Δ : ℕ} : Copy (Fin m) Δ ↪ ℕ :=
  (finProdFinEquiv : Fin m × Fin Δ ≃ Fin (m*Δ)).toEmbedding.trans Fin.valEmbedding

theorem rankCopies (m Δ : ℕ) : (copies m Δ).map rankCopy = List.range (m*Δ) := by
  have rank (f : Fin m) (j : Fin Δ) : rankCopy (f,j) = f.val*Δ+j.val := by
    change j.val + Δ*f.val = f.val*Δ+j.val
    ring
  have h : List.range (m*Δ) = List.ofFn (fun k : Fin (m*Δ) => k.val) := by
    apply List.ext_getElem <;> simp
  rw [h, List.ofFn_mul (fun k : Fin (m*Δ) => k.val)]
  simp only [copies,List.map_flatten,List.map_ofFn,Function.comp_def,rank]

theorem layout (m Δ : ℕ) (g : Graph (Fin m) Δ) :
    (copies m Δ).flatMap (fun h => (copies m Δ).map (fun i => decide ((i,h) ∈ g))) =
    graphLayout m Δ (fun f j f' j' => decide (((f',j'),(f,j)) ∈ g)) := by
  simp only [copies, graphLayout,rowLayout,List.flatMap_def,List.map_flatten,List.map_ofFn,
    Function.comp_def,List.flatten_flatten]

theorem expanded_graphLayout {m Δ n : ℕ} {A : Finset (Copy (Fin m) Δ)}
    (e : Fin n ≃ ↥A) (g : SparseGraph.Graph n n) :
    expanded ((List.range (m*Δ),List.ofFn (fun j => rankCopy (e j).val)),SparseGraph.ListOperation.view g) =
      graphLayout m Δ (fun f j f' j' => decide (((f',j'),(f,j)) ∈ physicalEdges e g)) := by
  rw [← rankCopies, expanded_view, layout]

#print axioms expanded_graphLayout
end KMeansPhysicalCopies.GraphOutput
