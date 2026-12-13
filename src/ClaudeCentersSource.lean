import ClaudeStateLayout
import ClaudeSamplerSource
import ClaudeQueryInput

/-!
# The centers of a physical state, read from its state word

Same-source file, compiled with OpenAI's pinned Lean 4.34.1 and with the project's Lean 4.20.1.
It imports the same-source files `ClaudeStateLayout` (rows of a state word), `ClaudeSamplerSource`
(`chunkRows`) and `ClaudeQueryInput` (`ratWord`).

The project's plan of a prepared run `U` (`PreparedRun.orderedPlan`, file
`formal-endpoint/OrderedSelection.lean`) maps a state `u` to the centers
`(physicalCenters U.clients U.initial.old (U.radius d) U.fallback u).image U.site`
(`formal-endpoint/PhysicalCenters.lean`, `TerminalCenters.lean`, `TerminalScan.lean`). This file
computes the mask of these centers from the state word of `u` and a context `Ctx` holding the data
of `U` that the centers read.

* `Ctx`: the number `n` of points, the number `m` of labels, the number `Δ` of copies per label, the
  client mask, the state word `start` of the initial state (its old rows are the original copies of
  the clients), the radius of every point, the fallback label and the point of every label.
* `ctxWord`: the context word, in OpenAI's word formats (`pairW` is `pairBits`, `wordsW` is
  `WordList.encode`, numbers in unary or in `Nat.bits`, radii as concatenated `ratWord`s).
* `fullBits`: the labels whose `Δ ≥ 1` copies are all active (`integralSites`).
* `restBit`: the clients that are intact (old row equal to the original row, `intact`) and whose
  original copies avoid the opened labels (the set `rest` of `packClients`).
* `cheapestOf` copies `KMeansHistory.cheapest`; `scanStep` is one step of `KMeansCompletion.scan` on
  the masks of the candidates and of the selected clients, and `selectedMask` runs it with the fuel
  `|rest|` of `packClients`.
* `bundleLabel`: the least label with a copy in a row, or the fallback (`bundleCenter`).
* `labelList`: the opened labels and the bundle labels of the selected clients, or the fallback
  alone when there are none (`baseCenters`, `centers`).
* `centersWord c w`: the mask over the `n` points of the images of these labels (`image U.site`).

`ClaudeCentersBridge` (Lean 4.20.1) proves `centersWord (ctxOf U d) (stateWord x)` is the mask of
the plan's centers at `x`; `ClaudeCentersMachine` (Lean 4.34.1) computes `centersWord c w` from
`pairBits (ctxWord c, w)` in polynomial time.
-/

namespace KMeansRuntime.Centers

/-- The data of a prepared run that its centers read. -/
structure Ctx where
  /-- number of points -/
  n : Nat
  /-- number of labels -/
  m : Nat
  /-- copies per label -/
  Δ : Nat
  /-- client mask over the points -/
  clients : List Bool
  /-- state word of the initial state -/
  start : List Bool
  /-- radius of every point -/
  radius : List ℚ
  /-- fallback label -/
  fallback : Nat
  /-- point of every label -/
  site : List Nat

/-! ## The context word -/

/-- OpenAI's `pairBits (x, y)`. -/
def pairW (x y : List Bool) : List Bool := x.flatMap (fun b => [true, b]) ++ [false] ++ y

/-- OpenAI's `WordList.encode`. -/
def wordsW : List (List Bool) → List Bool
  | [] => []
  | w :: ws => true :: pairW w (wordsW ws)

/-- A number in unary. -/
def unary (k : Nat) : List Bool := List.replicate k true

/-- The context word: unary `n`, `m`, `Δ` and `m * Δ`, the client mask, the initial state word, the
`ratWord`s of the radii, the fallback label and the word list of the points of the labels, labels
and points in `Nat.bits`. -/
def ctxWord (c : Ctx) : List Bool :=
  pairW (unary c.n) (pairW (unary c.m) (pairW (unary c.Δ) (pairW (unary (c.m * c.Δ))
    (pairW c.clients (pairW c.start (pairW (c.radius.map KMeansLP.QueryInput.ratWord).flatten
      (pairW (Nat.bits c.fallback) (wordsW (c.site.map Nat.bits)))))))))

/-! ## Rows and blocks -/

/-- The active row of a state word. -/
def actRow (c : Ctx) (w : List Bool) : List Bool := Layout.activeRow c.m c.Δ w

/-- The old row of point `j` in a state word. -/
def oldRow (c : Ctx) (w : List Bool) (j : Nat) : List Bool := Layout.oldRow c.m c.Δ j w

/-- The original old row of point `j`: its old row in the initial state word. -/
def origRow (c : Ctx) (j : Nat) : List Bool := Layout.oldRow c.m c.Δ j c.start

/-- The `m` blocks of `Δ` bits of a row, one per label. -/
def blocks (c : Ctx) (row : List Bool) : List (List Bool) := Sampler.chunkRows c.Δ c.m row

/-- A label is opened when it has `Δ ≥ 1` copies, all active (`integralSites`). -/
def openBit (Δ : Nat) (b : List Bool) : Bool := decide (0 < Δ) && decide (b = List.replicate Δ true)

/-- The opened labels of a state word. -/
def fullBits (c : Ctx) (w : List Bool) : List Bool := (blocks c (actRow c w)).map (openBit c.Δ)

/-- The labels with a copy in a row. -/
def labelBits (c : Ctx) (row : List Bool) : List Bool := (blocks c row).map (fun b => b.any id)

/-- Two bit rows share a set position. -/
def meets (r s : List Bool) : Bool := (List.zipWith (fun a b => a && b) r s).any id

/-- Point `j` is a client, its old row is its original row (`intact`), and its original copies
avoid the opened labels (`rest` in `packClients`). -/
def restBit (c : Ctx) (w : List Bool) (j : Nat) : Bool :=
  (c.clients[j]?.getD false && decide (oldRow c w j = origRow c j)) &&
    !meets (labelBits c (origRow c j)) (fullBits c w)

/-- The mask of `rest`. -/
def restMask (c : Ctx) (w : List Bool) : List Bool := (List.range c.n).map (restBit c w)

/-! ## The greedy scan -/

/-- The set positions of a mask, in increasing order. -/
def members (cand : List Bool) : List Nat := (List.range cand.length).filter (fun i => cand[i]?.getD false)

/-- Copy of `KMeansHistory.cheapest`: the first entry of least price. -/
def cheapestOf (price : Nat → ℚ) : List Nat → Option Nat
  | [] => none
  | a :: xs =>
    match cheapestOf price xs with
    | none => some a
    | some b => if price a ≤ price b then some a else some b

/-- The radius of point `i`. -/
def price (c : Ctx) (i : Nat) : ℚ := c.radius.getD i 0

/-- The candidates after picking `i`: those whose original copies avoid the copies of `i`. -/
def dropMeeting (c : Ctx) (i : Nat) (cand : List Bool) : List Bool :=
  (List.range cand.length).map (fun j => cand[j]?.getD false && !meets (origRow c i) (origRow c j))

/-- The mask `sel` with position `i` set. -/
def setBit (i : Nat) (sel : List Bool) : List Bool :=
  (List.range sel.length).map (fun j => sel[j]?.getD false || decide (j = i))

/-- One step of `scan` on the masks of the candidates and of the selected points: pick the first
candidate of least radius, select it and drop the candidates meeting it. -/
def scanStep (c : Ctx) (st : List Bool × List Bool) : List Bool × List Bool :=
  match cheapestOf (price c) (members st.1) with
  | none => st
  | some i => (dropMeeting c i st.1, setBit i st.2)

/-- The selected points of `packClients`: `|rest|` steps of the scan from `rest`. -/
def selectedMask (c : Ctx) (w : List Bool) : List Bool :=
  ((members (restMask c w)).foldl (fun st _ => scanStep c st)
    (restMask c w, List.replicate c.n false)).2

/-! ## The labels and the mask of the centers -/

/-- The least label with a copy in the row, or the fallback (`bundleCenter`). -/
def bundleLabel (c : Ctx) (row : List Bool) : Nat :=
  ((List.range c.m).find? (fun f => (labelBits c row)[f]?.getD false)).getD c.fallback

/-- The labels of the centers: the opened labels and the bundle labels of the selected points, or
the fallback alone when there are none (`centers`). -/
def labelList (c : Ctx) (w : List Bool) : List Nat :=
  let S := members (fullBits c w) ++ (members (selectedMask c w)).map (fun i => bundleLabel c (origRow c i))
  if S.isEmpty then [c.fallback] else S

/-- **The mask of the centers.** Point `p` is a center when it is the point of a label of
`labelList`. -/
def centersWord (c : Ctx) (w : List Bool) : List Bool :=
  (List.range c.n).map (fun p => (labelList c w).any (fun f => c.site.getD f 0 == p))

#print axioms pairW
#print axioms wordsW
#print axioms ctxWord
#print axioms fullBits
#print axioms restMask
#print axioms cheapestOf
#print axioms scanStep
#print axioms selectedMask
#print axioms bundleLabel
#print axioms labelList
#print axioms centersWord

end KMeansRuntime.Centers
