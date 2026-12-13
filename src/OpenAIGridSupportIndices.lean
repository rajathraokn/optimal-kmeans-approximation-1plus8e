import OpenAIGridStarTables
import GridCoordinateOrder
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

def targetLists (d : StarTables) : List (List ℕ) :=
  d.1.map (fun r => r.2.2) ++ (d.2.1.map (fun r => [r.1.1]) ++ d.2.2.map (fun r => [r.1]))

@[fun_prop] theorem targetLists_poly : Poly targetLists := by
  have join {α β : Type} [Coding α] [Coding β] [Inhabited β] {f g : α → List β}
      (hf : Poly f) (hg : Poly g) : Poly (fun v => f v ++ g v) :=
    Poly.comp (g:=fun v => (f v,g v)) Poly.list_append (Poly.pair hf hg)
  unfold targetLists
  apply join
  · apply Poly.list_map <;> fun_prop
  apply join <;> apply Poly.list_map <;> fun_prop

#print axioms targetLists_poly
end
end KMeansLP.GridEncoding
