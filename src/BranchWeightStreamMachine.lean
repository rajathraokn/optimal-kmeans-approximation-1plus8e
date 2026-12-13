import BranchSuccessorMachine
import ClaudeThresholdMachine

/-! Running the inner physical branch on encoded data. The graph and the two
lists of weighted actions are inputs. The threshold, successors, mixture weights
and the ticket generator's stream are computed by this machine. -/
set_option maxHeartbeats 600000

namespace KMeansRuntime.Branch

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic KMeansLP.FieldMachines KMeansRuntime.Threshold
open BinaryOpeningPayment (field field_computes field_encode)

private abbrev Word := List Bool

/-- A fixed number of copies of a unary size word. The degree is fixed by the accuracy. -/
private noncomputable def copiesSize {f : Word → Word} (hf : PolyComputes f) (d : ℕ) :
    PolyComputes (fun x => List.replicate ((f x).length * d) true) := by
  induction d with
  | zero => simpa only [Nat.mul_zero, List.replicate_zero] using (const_computes [])
  | succ d ih =>
    have hu := apB (mapBits_computes (fun _ _ => true)) ((const_computes []).pair hf)
    simp only [mapBits_eq, List.map_const'] at hu
    simpa only [Nat.mul_succ, List.replicate_add] using ih.append hu

/-- Context of a single sampled graph. Only the length of the first word is read. -/
def graphContext (m : ℕ) (w gw : Word) : Word :=
  WordList.encode [List.replicate m true, w, gw]

private def mOf (x : Word) := (field 0 x).length
private def wOf (x : Word) := field 1 x
private def gOf (x : Word) := field 2 x

private def limitOf (d p q : ℕ) (c : Word) :=
  capWord d p q ((wOf c).take (mOf c * d)) (gOf c)

private noncomputable def capBits (d p q : ℕ) :
    PolyComputes (fun c => (limitOf d p q c).bits) := by
  have hn := apB UnaryResources.lengthBits_computes (copiesSize (field_computes 0) d)
  have hc := apB (capStateMachine d p q) (hn.pair ((field_computes 1).pair (field_computes 2)))
  simpa only [UnaryResources.lengthBits_eq, List.length_replicate, extractPrefix_pairBits,
    discardPrefix_pairBits, value_bits, limitOf, mOf, wOf, gOf] using hc

/-- Rewrite one sample of the inner branch. The tag is fixed for the whole list. -/
private noncomputable def updateAtom (balanced : Bool) (d p q : ℕ) (y : Word) : Word :=
  let c := extractPrefix y
  let row := discardPrefix y
  let half := BinaryRational.encode (BinaryRational.decode (extractPrefix row) / 2)
  let act := discardPrefix row
  let update := if balanced then succBal else succUnbal
  pairBits (half, update (mOf c) d (limitOf d p q c) (wOf c) (gOf c) act)

private noncomputable def updateAtom_computes (balanced : Bool) (d p q : ℕ) :
    PolyComputes (updateAtom balanced d p q) := by
  have hn := copiesSize (apB (field_computes 0) extractPrefix_computes) d
  have hd := const_computes (List.replicate d true)
  have hc := apB (capBits d p q) extractPrefix_computes
  have hw := apB (field_computes 1) extractPrefix_computes
  have hg := apB (field_computes 2) extractPrefix_computes
  have hs := apB discardPrefix_computes discardPrefix_computes
  have hq := RatOps.ofWords (apB extractPrefix_computes discardPrefix_computes)
  have half := RatOps.div hq (RatOps.const 2)
  cases balanced with
  | false =>
    exact half.pair (succUnbal_computes (m := fun y => mOf (extractPrefix y))
      (d := fun _ => d) hn hd hc hw hg hs)
  | true =>
    exact half.pair (succBal_computes (m := fun y => mOf (extractPrefix y))
      (d := fun _ => d) hn hd hc hw hg hs)

private theorem updateAtom_spec (balanced : Bool) (m d p q : ℕ) (w gw act : Word) (z : ℚ) :
    updateAtom balanced d p q (pairBits (graphContext m w gw, pairBits (BinaryRational.encode z, act))) =
      pairBits (BinaryRational.encode (z / 2 * 1),
        (if balanced then succBal else succUnbal) m d (capWord d p q (w.take (m*d)) gw) w gw act) := by
  simp [updateAtom, limitOf, mOf, wOf, gOf, graphContext, field_encode, extractPrefix_pairBits,
    discardPrefix_pairBits, BinaryRational.decode_encode]

/-- Word containing the context, then the balanced and unbalanced weighted samples. -/
def branchInput (m : ℕ) (w gw : Word) (b u : List (ℚ × Word)) : Word :=
  WordList.encode [graphContext m w gw, Ticket.atomsWord b, Ticket.atomsWord u]

noncomputable def branchRows (d p q : ℕ) (x : Word) : Word :=
  WordList.mapWith (updateAtom true d p q) (pairBits (field 0 x, field 1 x)) ++
    WordList.mapWith (updateAtom false d p q) (pairBits (field 0 x, field 2 x))

noncomputable def branchRows_computes (d p q : ℕ) : PolyComputes (branchRows d p q) :=
  (apB (WordList.mapWith_computes (updateAtom_computes true d p q))
    ((field_computes 0).pair (field_computes 1))).append
  (apB (WordList.mapWith_computes (updateAtom_computes false d p q))
    ((field_computes 0).pair (field_computes 2)))

theorem branchRows_spec (m d p q : ℕ) (w gw : Word) (b u : List (ℚ × Word)) :
    branchRows d p q (branchInput m w gw b u) =
      Ticket.atomsWord (branchAtoms m d (capWord d p q (w.take (m*d)) gw) w gw b u) := by
  simp only [branchRows, branchInput, field_encode, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Ticket.atomsWord, WordList.mapWith_encode,
    ← WordList.encode_append, List.map_map, Function.comp_def, updateAtom_spec, branchAtoms,
    List.map_append, ite_true, Bool.false_eq_true, ite_false]

/-- Convert the native binary rational to the project's concatenable rational encoding. -/
private def streamRat (x : Word) :=
  hdB (extractPrefix x) :: pairBits ((extractPrefix x).tail, pairBits (discardPrefix x, []))

private noncomputable def streamRat_computes : PolyComputes streamRat := by
  have h := (hdB_computes extractPrefix_computes).append
    ((apB tail_computes extractPrefix_computes).pair (discardPrefix_computes.pair (const_computes [])))
  unfold streamRat
  simpa only [List.singleton_append] using h

private theorem streamRat_encode (z : ℚ) :
    streamRat (BinaryRational.encode z) = KMeansLP.QueryInput.ratWord z := by
  have h := KMeansLP.QueryInput.ratWord_append_bits z []
  rw [List.append_nil] at h
  rw [h]
  simp only [streamRat, BinaryRational.encode, Signed.encode, extractPrefix_pairBits,
    discardPrefix_pairBits, hdB, List.head?_cons, Option.getD_some, List.tail_cons]

/-- Converts the native atom word into the exact input of the ticket constructor. -/
noncomputable def streamOfRows (x : Word) : Word :=
  pairBits (concatWords (WordList.mapWith (fun y => streamRat (extractPrefix (discardPrefix y)))
    (pairBits ([], x))), WordList.mapWith (fun y => discardPrefix (discardPrefix y)) (pairBits ([], x)))

noncomputable def streamOfRows_computes : PolyComputes streamOfRows := by
  have h := (const_computes []).pair id_computes
  exact (concatWords_computes (apB (WordList.mapWith_computes
    (apB streamRat_computes (apB extractPrefix_computes discardPrefix_computes))) h)).pair
    (apB (WordList.mapWith_computes (apB discardPrefix_computes discardPrefix_computes)) h)

theorem streamOfRows_spec (atoms : List (ℚ × Word)) :
    streamOfRows (Ticket.atomsWord atoms) = Ticket.weightStreamWord atoms := by
  simp only [streamOfRows, Ticket.atomsWord, WordList.mapWith_encode, concatWords_encode,
    List.map_map, Function.comp_def, extractPrefix_pairBits, discardPrefix_pairBits,
    streamRat_encode, Ticket.weightStreamWord]

/-- For a fixed graph, build the ordered stream of transition weights and successors. -/
noncomputable def branchStream (d p q : ℕ) (x : Word) := streamOfRows (branchRows d p q x)

noncomputable def branchStream_computes (d p q : ℕ) : PolyComputes (branchStream d p q) :=
  by
    unfold branchStream
    exact apB streamOfRows_computes (branchRows_computes d p q)

theorem branchStream_spec (m d p q : ℕ) (w gw : Word) (b u : List (ℚ × Word)) :
    branchStream d p q (branchInput m w gw b u) =
      Ticket.weightStreamWord (branchAtoms m d (capWord d p q (w.take (m*d)) gw) w gw b u) := by
  rw [branchStream, branchRows_spec, streamOfRows_spec]

#print axioms branchStream_computes
#print axioms branchStream_spec
end KMeansRuntime.Branch
