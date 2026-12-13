import OpenAIColumnReadout
import OpenAIAssignmentFields
namespace KMeansLP.MetricSolver
open KMeansHistory KMeansBoxQuery QueryInput QueryBridge FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations
noncomputable section

private def chargeOp (v : List Bool) := readColumn (pairBits
  ([false,true,true,true,true,false] ++ discardPrefix v,extractPrefix v))

def chargeTable (w : List Bool) := WordList.mapWith chargeOp
  (pairBits (w,maskIndices (facMaskOf w)))

private def thenWord {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun w => g (f w)) := hf.comp hg

private def chargeStep : PolyComputes chargeOp := by
  let inner := ((const_computes [false,true,true,true,true,false]).append discardPrefix_computes).pair extractPrefix_computes
  let result := thenWord inner readColumnMachine
  exact result

def chargeTableMachine : PolyComputes chargeTable := by
  let input := id_computes.pair (maskIndices_computes facMaskOf_computes)
  let result := thenWord input (WordList.mapWith_computes chargeStep)
  exact result

theorem chargeTable_exact (I : MetricInput) (F : Finset (Fin I.n)) (hf : F.Nonempty) :
    chargeTable (restrictedInput (tableOf I) F) = WordList.encode
      ((ascending F).map (fun i => BinaryRational.encode ((assignment I F hf).μ i))) := by
  let w := restrictedInput (tableOf I) F
  have mask : facMaskOf w = QueryInput.mask F := facMaskOf_restricted (tableOf I) F
  change WordList.mapWith chargeOp (pairBits (w,maskIndices (facMaskOf w))) = _
  rw [mask,maskIndices_mask,WordList.mapWith_encode,List.map_map]
  apply congrArg WordList.encode
  apply List.map_congr_left
  intro i _
  change chargeOp (pairBits (w,ptW i)) = _
  simp only [chargeOp,extractPrefix_pairBits,discardPrefix_pairBits]
  have h := metricColumn I F hf (.inl (.inr (upper i)))
  exact h.trans (congrArg BinaryRational.encode ((assignment_fields I F hf).2.2.2.1 i).symm)

def rentTag : List Bool := [false,true,true,true,false]

def rentWord (w : List Bool) := readColumn (pairBits (rentTag,w))

def rentMachine : PolyComputes rentWord := by
  let input := (const_computes rentTag).pair id_computes
  let result := thenWord input readColumnMachine
  exact result

theorem rentWord_exact (I : MetricInput) (F : Finset (Fin I.n)) (hf : F.Nonempty) :
    rentWord (restrictedInput (tableOf I) F) = BinaryRational.encode (assignment I F hf).rent := by
  have h := metricColumn I F hf (.inl (.inr budget))
  exact h.trans (congrArg BinaryRational.encode (assignment_fields I F hf).2.2.2.2.symm)

#print axioms rentMachine
#print axioms rentWord_exact
#print axioms chargeTable_exact
#print axioms chargeTableMachine
end
end KMeansLP.MetricSolver
