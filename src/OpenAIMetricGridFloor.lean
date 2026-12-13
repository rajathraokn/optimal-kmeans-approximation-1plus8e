import OpenAIClientDualTable
import OpenAIFacilityDualTable
import ClaudeHardMachine
import ClaudeHardBridge
import LPGridStart

namespace KMeansLP.MetricSolver
open KMeansHistory KMeansBoxQuery QueryInput QueryBridge FieldMachines KMeansRuntime.Hard
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open scoped BigOperators
noncomputable section

def tableSum (w : List Bool) := BinaryRational.decode (RationalArray.sumWords w)

private def tableSumMachine {f} (h : PolyComputes f) :
    PolyComputes (fun w => BinaryRational.encode (tableSum (f w))) :=
  RatOps.ofWords (h.comp RationalArray.sumWords_computes)

private theorem sum_table {n : ℕ} (S : Finset (Fin n)) (v : S → ℚ) :
    tableSum (WordList.encode ((ascending S).map (fun i => BinaryRational.encode (v i)))) = ∑ i, v i := by
  have hb : ((ascending S).map v).sum = ∑ i, v i := by
    calc
      _ = (S.attach.toList.map v).sum := ((S.attach.sort_perm_toList _).map v).sum_eq
      _ = ∑ i ∈ S.attach, v i := Finset.sum_map_toList _ _
      _ = _ := by simp
  have he := RationalArray.sumWords_encode ((ascending S).map v)
  simp only [RationalArray.encode,List.map_map,Function.comp_def,hb] at he
  exact (congrArg BinaryRational.decode he).trans (BinaryRational.decode_encode _)

def floorValue (h : ℚ) (w : List Bool) : ℚ :=
  h * (tableSum (clientDualTable w) - (value (kOf w):ℚ)*BinaryRational.decode (rentWord w) -
        tableSum (chargeTable w)) / ((countMask (clientMaskOf w):ℚ)+1)

def floorMachine (h : ℚ) : PolyComputes (fun w => BinaryRational.encode (floorValue h w)) := by
  let k := RatOps.nat kOf_computes
  let c := RatOps.nat (countBits_computes clientMaskOf_computes)
  let a := tableSumMachine clientDualTableMachine
  let u := tableSumMachine chargeTableMachine
  let r := RatOps.ofWords rentMachine
  let num := RatOps.mul (RatOps.const h) (RatOps.sub (RatOps.sub a (RatOps.mul k r)) u)
  have hc : PolyComputes (fun w => BinaryRational.encode (countMask (clientMaskOf w):ℚ)) := by
    simpa only [value_bits] using c
  exact RatOps.div num (RatOps.add hc (RatOps.const 1))

theorem floorValue_exact (h : ℚ) (I : MetricInput) (F : Finset (Fin I.n)) (hf : F.Nonempty) :
    floorValue h (restrictedInput (tableOf I) F) = lpFloor I.d I.clients F I.k (assignment I F hf) h := by
  let w := restrictedInput (tableOf I) F
  have ka : kOf w = I.k.bits := kOf_restricted (tableOf I) F
  have cm : clientMaskOf w = KMeansHistory.mask I.clients := clientMaskOf_restricted (tableOf I) F
  have a := clientDualTable_exact I F hf
  have m := chargeTable_exact I F hf
  have r := rentWord_exact I F hf
  change floorValue h w = _
  unfold floorValue
  rw [ka,value_bits,cm,countMask_mask]
  change clientDualTable w = _ at a
  change chargeTable w = _ at m
  change rentWord w = _ at r
  rw [r,BinaryRational.decode_encode,a,m,sum_table,sum_table,lpFloor,dualValue,sum_extend,sum_extend]

#print axioms floorMachine
#print axioms floorValue_exact
end
end KMeansLP.MetricSolver
