import OpenAIColumnReadout
import OpenAIAssignmentFields
namespace KMeansLP.MetricSolver
open KMeansHistory KMeansBoxQuery QueryInput QueryBridge FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations
noncomputable section

private def openingOp (v : List Bool) := readColumn (pairBits
  ([false,false,true] ++ discardPrefix v,extractPrefix v))

def openingTable (w : List Bool) := WordList.mapWith openingOp
  (pairBits (w,maskIndices (facMaskOf w)))

private def thenWord {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun w => g (f w)) := hf.comp hg

private def openingStep : PolyComputes openingOp := by
  let inner := ((const_computes [false,false,true]).append discardPrefix_computes).pair extractPrefix_computes
  let result := thenWord inner readColumnMachine
  exact result

def openingTableMachine : PolyComputes openingTable := by
  let input := id_computes.pair (maskIndices_computes facMaskOf_computes)
  let result := thenWord input (WordList.mapWith_computes openingStep)
  exact result

theorem openingTable_exact (I : MetricInput) (F : Finset (Fin I.n)) (hf : F.Nonempty) :
    openingTable (restrictedInput (tableOf I) F) = WordList.encode
      ((ascending F).map (fun i => BinaryRational.encode ((assignment I F hf).opening i))) := by
  let w := restrictedInput (tableOf I) F
  have mask : facMaskOf w = QueryInput.mask F := facMaskOf_restricted (tableOf I) F
  change WordList.mapWith openingOp (pairBits (w,maskIndices (facMaskOf w))) = _
  rw [mask,maskIndices_mask,WordList.mapWith_encode,List.map_map]
  apply congrArg WordList.encode
  apply List.map_congr_left
  intro i _
  change openingOp (pairBits (w,ptW i)) = _
  simp only [openingOp,extractPrefix_pairBits,discardPrefix_pairBits]
  have h := metricColumn I F hf (.inl (.inl (.inr i)))
  exact h.trans (congrArg BinaryRational.encode ((assignment_fields I F hf).1 i).symm)

#print axioms openingTable_exact
#print axioms openingTableMachine
end
end KMeansLP.MetricSolver
