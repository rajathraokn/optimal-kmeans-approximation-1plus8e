import BranchWeightStreamMachine

/-! Transform a materialized graph law and its conditional action laws into a
round's ticket stream. The outer sum is an ordered list bind. -/
set_option maxHeartbeats 600000

namespace KMeansRuntime.Branch

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic KMeansLP.FieldMachines KMeansRuntime.Threshold

private abbrev Word := List Bool

private noncomputable def scaleRow (y : Word) : Word :=
  let row := discardPrefix y
  pairBits (BinaryRational.encode (BinaryRational.decode (extractPrefix y) *
    BinaryRational.decode (extractPrefix row)), discardPrefix row)

private noncomputable def scaleRow_computes : PolyComputes scaleRow :=
  (RatOps.mul (RatOps.ofWords extractPrefix_computes)
    (RatOps.ofWords (apB extractPrefix_computes discardPrefix_computes))).pair
    (apB discardPrefix_computes discardPrefix_computes)

private theorem scaleRows_spec (p : ℚ) (children : List (ℚ × Word)) :
    WordList.mapWith scaleRow (pairBits (BinaryRational.encode p, Ticket.atomsWord children)) =
      Ticket.atomsWord (children.map (fun x => (p * x.1, x.2))) := by
  simp only [Ticket.atomsWord, WordList.mapWith_encode, List.map_map, Function.comp_def,
    scaleRow, extractPrefix_pairBits, discardPrefix_pairBits, BinaryRational.decode_encode]

/-- Apply the given conditional distribution machine to an outer outcome, then scale
every resulting weight by the outer weight. -/
private noncomputable def weightedChildren (child : Word → Word) (x : Word) : Word :=
  let row := discardPrefix x
  WordList.mapWith scaleRow (pairBits (extractPrefix row, child (discardPrefix row)))

private noncomputable def weightedChildren_computes {child : Word → Word} (h : PolyComputes child) :
    PolyComputes (weightedChildren child) := by
  have hw := apB extractPrefix_computes discardPrefix_computes
  have hc := apB h (apB discardPrefix_computes discardPrefix_computes)
  have mapper := WordList.mapWith_computes (f := scaleRow) scaleRow_computes
  have composed := apB mapper (hw.pair hc)
  exact composed

/-- Ordered bind of an encoded outer distribution with a word machine for each child list. -/
noncomputable def bindRows (child : Word → Word) (outer : Word) : Word :=
  concatWords (WordList.mapWith (weightedChildren child) (pairBits ([], outer)))

noncomputable def bindRows_computes {child : Word → Word} (h : PolyComputes child) :
    PolyComputes (bindRows child) := by
  unfold bindRows
  exact concatWords_computes (apB (WordList.mapWith_computes (weightedChildren_computes h))
    ((const_computes []).pair id_computes))

private theorem atomsWord_append (a b : List (ℚ × Word)) :
    Ticket.atomsWord (a ++ b) = Ticket.atomsWord a ++ Ticket.atomsWord b := by
  simp only [Ticket.atomsWord, List.map_append, WordList.encode_append]

theorem bindRows_spec {α : Type*} (outer : List (ℚ × α)) (payload : α → Word)
    (children : α → List (ℚ × Word)) (child : Word → Word)
    (h : ∀ a, child (payload a) = Ticket.atomsWord (children a)) :
    bindRows child (Ticket.atomsWord (outer.map (fun a => (a.1, payload a.2)))) =
      Ticket.atomsWord (outer.flatMap (fun a => (children a.2).map (fun c => (a.1 * c.1, c.2)))) := by
  unfold bindRows
  conv_lhs => unfold Ticket.atomsWord
  simp only [WordList.mapWith_encode, concatWords_encode, List.map_map, Function.comp_def,
    weightedChildren, extractPrefix_pairBits, discardPrefix_pairBits, h, scaleRows_spec]
  induction outer with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, atomsWord_append, ih]

/-- Machine for a round with a materialized outer table, each row holding the
state, graph word and two conditional action lists in the format of branchInput. -/
noncomputable def physicalRoundStream (d p q : ℕ) (outer : Word) : Word :=
  streamOfRows (bindRows (branchRows d p q) outer)

noncomputable def physicalRoundStream_computes (d p q : ℕ) : PolyComputes (physicalRoundStream d p q) := by
  unfold physicalRoundStream
  exact apB streamOfRows_computes (bindRows_computes (branchRows_computes d p q))

theorem physicalRoundStream_spec {G : Type*} (m d p q : ℕ) (state : Word)
    (graphs : List (ℚ × G)) (gw : G → Word) (bal unbal : G → List (ℚ × Word)) :
    physicalRoundStream d p q (Ticket.atomsWord (graphs.map (fun a =>
      (a.1, branchInput m state (gw a.2) (bal a.2) (unbal a.2))))) =
    Ticket.weightStreamWord (graphs.flatMap (fun a =>
      (branchAtoms m d (capWord d p q (state.take (m*d)) (gw a.2)) state
          (gw a.2) (bal a.2) (unbal a.2)).map (fun c => (a.1 * c.1, c.2)))) := by
  unfold physicalRoundStream
  rw [bindRows_spec graphs _ _ _ (fun g => branchRows_spec m d p q state (gw g) (bal g) (unbal g)),
    streamOfRows_spec]

#print axioms physicalRoundStream_computes
#print axioms physicalRoundStream_spec
end KMeansRuntime.Branch
