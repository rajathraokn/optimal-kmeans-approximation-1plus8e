import OpenAIIntegerAtoms
import ClaudeTicketMachine
import OAI.Combinatorics.KMedian.Sparse.SparseListTrim
import OAI.Combinatorics.KMedian.Binary.BinaryFloor
import OAI.Combinatorics.KMedian.Binary.BinaryBooleanLists
import OAI.Combinatorics.KMedian.Compression.GaussianListOperations

/-! Convert a common-denominator OpenAI table on outcome words to the atom
word consumed by the k-means transition machine. -/
namespace KMeansPhysicalCopies.SparseOutput
open OAI.MetricKMedian Binary Binary.Automatic SparseIntegerLaw.BinarySparse
open OAI.MetricKMedianRecovery (pairBits)
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine

@[fun_prop] theorem natBits_poly : Poly (fun n : ℕ => n.bits) := by
  exact ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

@[fun_prop] theorem pairBits_poly : Poly pairBits := by
  unfold pairBits
  have hh : Poly (fun p : List Bool × List Bool =>
      p.1.flatMap (fun b => [true,b])) := by apply Poly.list_flatMap <;> fun_prop
  fun_prop

@[fun_prop] theorem ratBits_poly : Poly BinaryRational.encode := by
  unfold BinaryRational.encode OAI.MetricKMedianRecovery.BitMachine.Signed.encode
  apply Poly.comp pairBits_poly
  apply Poly.pair
  · have sign : Poly (fun q : ℚ => decide (q.num < 0)) := by
      have hh : Poly (fun q : ℚ => decide (q < 0)) := by fun_prop
      simpa only [Rat.num_neg] using hh
    have mag : Poly (fun q : ℚ => q.num.natAbs.bits) := by fun_prop
    exact Poly.comp Poly.list_cons (Poly.pair sign mag)
  · fun_prop

private def frameWords (xs : List (List Bool)) : List Bool :=
  xs.flatMap (fun w => true :: pairBits (w,[]))

private theorem frameWords_eq (xs : List (List Bool)) : frameWords xs = WordList.encode xs := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    simp only [frameWords,List.flatMap_cons,WordList.encode,WordList.cons,pairBits,
      List.append_nil,List.append_assoc,List.cons_append] at ih ⊢
    rw [ih]

@[fun_prop] theorem frameWords_poly : Poly frameWords := by
  unfold frameWords
  apply Poly.list_flatMap <;> fun_prop

@[fun_prop] theorem wordList_poly : Poly WordList.encode := by
  rw [← funext frameWords_eq]
  exact frameWords_poly

@[fun_prop] theorem atomsWord_poly : Poly KMeansRuntime.Ticket.atomsWord := by
  unfold KMeansRuntime.Ticket.atomsWord
  have hp : Poly (fun xs : List (ℚ × List Bool) =>
      frameWords (xs.map (fun a => pairBits (BinaryRational.encode a.1,a.2)))) := by
    apply Poly.comp frameWords_poly
    apply Poly.list_map <;> fun_prop
  simpa only [frameWords_eq] using hp

def weightsAndWords (x : Data (List Bool)) : List (ℚ × List Bool) :=
  (x.1.2.zip x.2).map fun a => ((a.1 : ℚ) / (x.1.1 : ℚ), a.2)

@[fun_prop] theorem weightsAndWords_poly : Poly weightsAndWords := by
  unfold weightsAndWords
  apply Poly.list_map <;> fun_prop

theorem weightsAndWords_raw {α : Type} (μ : SparseIntegerLaw α) (w : α → List Bool) :
    weightsAndWords ((μ.law.denominator,List.ofFn μ.law.numerator),μ.states.toList.map w) =
      (integerLawAtoms μ).map (fun a => (a.1,w a.2)) := by
  have hv : μ.states.toList = List.ofFn (fun i : Fin μ.length => μ.states[i.val]) := by
    apply List.ext_getElem <;> simp
  simp only [weightsAndWords, hv, List.map_ofFn, Gaussian.ListOperation.zip_ofFn,
    integerLawAtoms, IntegerLaw.rational, Function.comp_def]

/-- Native finite-work polynomial-time program, from an upstream integer
law holding outcome words to the project's literal bit string. -/
noncomputable def atomsProgram : PolyProgram (ed (encodeList encodeBool)) id
    (fun x : Data (List Bool) => KMeansRuntime.Ticket.atomsWord (weightsAndWords x)) :=
  ((Poly.comp atomsWord_poly weightsAndWords_poly).program.comp BooleanLists.unpackProgram)

#print axioms weightsAndWords_raw
#print axioms atomsProgram
end KMeansPhysicalCopies.SparseOutput
