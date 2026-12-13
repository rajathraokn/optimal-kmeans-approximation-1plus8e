import OpenAIGridTransfer
import OpenAIGridBlocks
import OpenAIGridCloseB
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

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

def secondInput {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (z : GeometryData) :=
  (bundleBlocks P.δ z,transfer P z)

@[fun_prop] theorem secondInput_poly {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) : Poly (secondInput P) := by
  exact Poly.pair (bundleBlocks_poly P.δ) (transfer_poly P)

def secondWord {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (w : List Bool) :=
  enc (secondInput P (geometryOf P.M (WordReader.read (α:=Raw) (gridInput h w))))
def secondWordMachine {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    OAI.MetricKMedianRecovery.BitMachine.PolyComputes (secondWord P) :=
  prepareWordProgram h (fun r : Raw => secondInput P (geometryOf P.M r))
    ((Poly.comp (secondInput_poly P) (geometryOf_poly P.M)).program)

def trueTransfer (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :=
  let B := x.setup h P.M P.δ
  let E := coordinates B.facilities B.reps B.owner
  let a := trueCounts x P
  handoff B.facilities B.owner (fun p => heft p.2) Δ (fun p => a.opening (.direct p))
    (incomingCount E a.activation)

theorem secondWord_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    let B := x.setup h P.M P.δ
    secondWord P x.query = enc (blockList B.facilities (blocks B.facilities B.reps B.owner),
      B.facilities.sort.map (trueTransfer x P)) := by
  have eq : x.query = x.word := (word_queryCode x).symm
  dsimp only
  rw [secondWord,eq,gridInput_exact,WordReader.read_enc,geometryOf_exact,secondInput,transfer_exact,
    bundleBlocks_exact x h P.M P.δ P.delta.1.le]
  rfl

#print axioms secondWordMachine
#print axioms secondWord_exact
end
end KMeansLP.GridEncoding
