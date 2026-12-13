import OpenAIColumnReadout
import OpenAIAssignmentFields
namespace KMeansLP.MetricSolver
open KMeansHistory KMeansBoxQuery QueryInput QueryBridge FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations
noncomputable section

private def clientDualOp (v : List Bool) := readColumn (pairBits
  ([false,true,false] ++ discardPrefix v,extractPrefix v))

def clientDualTable (w : List Bool) := WordList.mapWith clientDualOp
  (pairBits (w,maskIndices (clientMaskOf w)))

private def thenWord {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun w => g (f w)) := hf.comp hg

private def clientDualStep : PolyComputes clientDualOp := by
  let inner := ((const_computes [false,true,false]).append discardPrefix_computes).pair extractPrefix_computes
  let result := thenWord inner readColumnMachine
  exact result

def clientDualTableMachine : PolyComputes clientDualTable := by
  let input := id_computes.pair (maskIndices_computes clientMaskOf_computes)
  let result := thenWord input (WordList.mapWith_computes clientDualStep)
  exact result

theorem clientDualTable_exact (I : MetricInput) (F : Finset (Fin I.n)) (hf : F.Nonempty) :
    clientDualTable (restrictedInput (tableOf I) F) = WordList.encode
      ((ascending I.clients).map (fun i => BinaryRational.encode ((assignment I F hf).α i))) := by
  let w := restrictedInput (tableOf I) F
  have mask : clientMaskOf w = QueryInput.mask I.clients := clientMaskOf_restricted (tableOf I) F
  change WordList.mapWith clientDualOp (pairBits (w,maskIndices (clientMaskOf w))) = _
  rw [mask,maskIndices_mask,WordList.mapWith_encode,List.map_map]
  apply congrArg WordList.encode
  apply List.map_congr_left
  intro i _
  change clientDualOp (pairBits (w,ptW i)) = _
  simp only [clientDualOp,extractPrefix_pairBits,discardPrefix_pairBits]
  have h := metricColumn I F hf (.inl (.inr (service i)))
  exact h.trans (congrArg BinaryRational.encode ((assignment_fields I F hf).2.2.1 i).symm)

#print axioms clientDualTable_exact
#print axioms clientDualTableMachine
end
end KMeansLP.MetricSolver
