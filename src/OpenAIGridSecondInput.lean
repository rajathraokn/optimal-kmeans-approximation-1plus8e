import OpenAIGridTransfer
import OpenAIGridBlocks
import OpenAIGridCloseB
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
open KMeansGridPrecision KMeansClipHandoff KMeansLinkedGrid KMeansBundleClosing

theorem bundleBlocks_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) :
    let B := x.setup h M δ
    bundleBlocks δ (encodedGeometry x h M) = blockList B.facilities (blocks B.facilities B.reps B.owner) := by
  dsimp only
  rw [bundleBlocks,pieceMask_exact x h M δ hδ,blockList_eq]
  apply congrArg (· ++ _)
  change (idsTrue (SparseGraph.ListOperation.setView _)).map _ = _
  erw [ids_sorted,←repOrder x h M δ,List.map_map,List.map_map]
  apply List.map_congr_left
  intro s _
  exact congrArg selectedIndices (ownership_exact x h M δ hδ s)

def trueTransfer (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :=
  let B := x.setup h P.M P.δ
  let E := coordinates B.facilities B.reps B.owner
  let a := trueCounts x P
  handoff B.facilities B.owner (fun p => heft p.2) Δ (fun p => a.opening (.direct p))
    (incomingCount E a.activation)

end
end KMeansLP.GridEncoding
