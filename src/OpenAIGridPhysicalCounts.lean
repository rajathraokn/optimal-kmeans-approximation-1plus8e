import OpenAIGridSolverOutput
import OpenAIComputedMetricGuarantee
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansRuntime.Hard KMeansBudget KMeansPhysicalCopies KMeansPhysicalCopies.GeneratedHistory
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansStageB KMeansGridPrecision KMeansLinkedGrid KMeansClipHandoff KMeansGridHandoff
local instance (priority := high) {n : ℕ} : DecidableEq (Label (Fin n)) :=
  (@KMeansGridInput.labelOrder (Fin n) _).toDecidableEq

set_option maxHeartbeats 650000 in
/-- On every hard restriction the program returns the counts used by explicitSlotRun_eq,
    in the sorted order of the LP pieces. -/
theorem physicalCounts_exact {ε : ℝ} (A : FixedAccuracy ε) (I : MetricInput)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G) :
    let data := solverStageInputs I A G hg
    let B := explicitStars A I.d I.clients G I.k data.W
    finalWord A.grid (queryCode I G) = enc
      (B.facilities.sort.map (explicitCounts A I.d I.clients G I.k data)) := by
  let x : Instance := ⟨I,G,Finset.card_pos.mp (lt_trans I.positive (hardRestriction_big hg))⟩
  have hw := solver_output x A.grid
  dsimp only [solverStageInputs,explicitCounts,explicitStars]
  rw [← MetricSolver.floorValue_exact]
  dsimp only [Instance.setup,Instance.cap,Instance.word,solverPlans,x] at hw
  exact hw

#print axioms physicalCounts_exact
#print axioms finalWordMachine
end
end KMeansLP.GridEncoding
