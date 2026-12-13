import OpenAIGridPhysicalCounts
import OpenAIGridUsedIndices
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


def usedWord {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (w : List Bool) :=
  enc (usedIndices (WordReader.read (α:=List ℕ) (finalWord P w)))

def usedWordMachine {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    OAI.MetricKMedianRecovery.BitMachine.PolyComputes (usedWord P) := by
  have eq : usedWord P = fun w => enc (usedIndices
      (finalB P (geometryOf P.M (WordReader.read (α:=Raw) (gridInput h w))))) := by
    funext w
    rw [usedWord,finalWord,WordReader.read_enc]
  rw [eq]
  exact prepareWordProgram h (fun r : Raw => usedIndices (finalB P (geometryOf P.M r)))
    ((Poly.comp usedIndices_poly (Poly.comp (finalB_poly P) (geometryOf_poly P.M))).program)

set_option maxHeartbeats 600000 in
theorem usedWord_exact {ε : ℝ} (A : FixedAccuracy ε) (I : MetricInput)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G) :
    let data := solverStageInputs I A G hg
    let B := explicitStars A I.d I.clients G I.k data.W
    let U := explicitSlotRun A I.d I.rationalMetric I.clients G I.k (hardRestriction_hard hg) data
    usedWord A.grid (queryCode I G) = enc
      (U.usedLabelsC.sort.map (fun p => @List.idxOf _ (@instBEqOfDecidableEq _ ((@KMeansGridInput.labelOrder (Fin I.n) _).toDecidableEq)) p B.facilities.sort)) := by
  dsimp only
  rw [usedWord,physicalCounts_exact A I G hg,WordReader.read_enc,explicitSlotRun_eq]
  let data := solverStageInputs I A G hg
  have hh := explicit_nonempty A I.d I.rationalMetric I.clients G I.k (hardRestriction_hard hg) data.W
  exact congrArg enc (usedIndices_exact _ hh (explicitCounts A I.d I.clients G I.k data)
    (2^A.exponent) (by positivity))

#print axioms usedWordMachine
#print axioms usedWord_exact
end
end KMeansLP.GridEncoding
