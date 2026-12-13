import Mathlib.Data.Rat.Defs
import ClaudeStateLayout

/-!
# Word level of one executed branch of `orderedRound`

Same-source file, compiled with OpenAI's pinned Lean 4.34.1 and with the project's Lean 4.20.1.
It imports only `Mathlib.Data.Rat.Defs` (for the weights) and `ClaudeStateLayout`.

`orderedRound S geom clock thr` (file `formal-physical/OrderedRound.lean`) draws a graph `G` from
the graph law, sets `B := thr S G`, and then, for that one graph, runs the law

  `bind (asHistory (mixBranches b u) _) (fun w => start (applyDraw S B (G, w)))`

where `(b, u)` are the balanced and unbalanced branch laws of `orderedBranches`. This file gives
the word-level functions of that inner law. The physical state `S` enters only through its state
word (`ClaudeStateLayout`), the graph and the samples through the encodings below, and the
threshold `B` through one natural number `cap` (`B * Δ < r ↔ cap ≤ r` for every count `r`).

Copies `(f, j)` of `Fin m × Fin Δ` are listed in the order of `Layout.rowLayout`: copy `(f, j)` has
index `f * Δ + j`, and `N = m * Δ` is the number of copies.

## Encodings

* `graphLayout m Δ edge`: a graph `G : Finset (Copy × Copy)` as an `N × N` bit matrix, row by row.
  Row number `f * Δ + j` belongs to the *source* copy `h = (f, j)` and holds, for every recipient
  copy `i = (f', j')` in layout order, the bit `edge f j f' j' = decide ((i, h) ∈ G)`.
  (The recipients of `h` are `A.filter fun i => (i, h) ∈ G`.)
* A balanced sample `raw : Finset Copy` is the row `Layout.rowLayout m Δ (· ∈ raw)`.
* `actionLayout m Δ none some`: an unbalanced sample `raw : Finset (Action)`, with
  `Action = Copy × Option Copy`, as `N` blocks of `N + 1` bits, one block per source copy `h` in
  layout order: first the bit of `(h, none)`, then the row of the bits of `(h, some i)`.
* A sample of `Sample = Finset Copy ⊕ Finset Action` is tagged with one bit: `false` for the
  balanced branch, `true` for the unbalanced branch (`succWord`).

## The successor state word

* Bit rows: `andRow`, `orRow`, `notRow`, `maskRow`, `countRow`, `anyRow`, `firstBit`.
* `chunks L w`: the consecutive blocks of `L` bits of `w`.
* `recRows a rows`: the recipient rows (graph rows restricted to the active row `a`);
  `balRow`, `bigRow`: the balanced sources (`card = Δ`) and the big sources (`cap ≤ card`).
* Balanced branch: `selBal` mirrors `selected` (a raw balanced source is selected when its
  recipients meet those of no other raw balanced source), `erasedBal` the union of the recipient
  rows of the selected sources, and the reset sources are `orRow big sel`.
* Unbalanced branch: `unbalFire` gives, per source, the erased copies of its fired actions
  (`targets` of `raw ∩ unbalancedSet`), `unbalSites` the sources whose site is reset.
* `spread Δ s`: the reset sites of the source bits `s` (a label is reset when one of its `Δ`
  copies is), copied to all `Δ` copies of the label.
* `succCore N Δ w E S`: `refill` and `keep` on the rows of the state word `w`, with the fallback
  of `applyDraw` (the word `w` itself when fewer than `Δ` copies stay active).
* `succBal`, `succUnbal`, `succWord`: the successor state word of one sample.

## The atoms of one executed branch

* `branchAtoms`: from the two encoded branch laws (lists of `(weight, sample word)`), the atoms
  `(q / 2 * 1, successor word)` of the inner law, balanced atoms first, in the order of
  `mixBranches` and `bind`.
-/

namespace KMeansRuntime.Branch
open KMeansRuntime.Layout

/-! ## Encodings -/

/-- The graph word: the row of source copy `(f, j)` lists the bits `edge f j f' j'` of the
recipient copies `(f', j')`; rows in layout order of the sources. -/
def graphLayout (m Δ : Nat) (edge : Fin m → Fin Δ → Fin m → Fin Δ → Bool) : List Bool :=
  (List.ofFn fun f => (List.ofFn fun j => rowLayout m Δ (edge f j)).flatten).flatten

/-- The word of an unbalanced sample: for every source copy `(f, j)`, the bit `none f j` of the
action `((f, j), none)`, then the row of the bits `some f j f' j'` of the actions
`((f, j), some (f', j'))`. -/
def actionLayout (m Δ : Nat) (none : Fin m → Fin Δ → Bool)
    (some : Fin m → Fin Δ → Fin m → Fin Δ → Bool) : List Bool :=
  (List.ofFn fun f => (List.ofFn fun j => none f j :: rowLayout m Δ (some f j)).flatten).flatten

/-! ## Bit rows -/

def andRow (u v : List Bool) : List Bool := List.zipWith (fun a b => a && b) u v

def orRow (u v : List Bool) : List Bool := List.zipWith (fun a b => a || b) u v

def notRow (u : List Bool) : List Bool := u.map fun b => !b

def maskRow (s : Bool) (u : List Bool) : List Bool := u.map fun b => s && b

/-- The number of set bits. -/
def countRow (u : List Bool) : Nat := (u.filter fun b => b).length

/-- Whether some bit is set. -/
def anyRow (u : List Bool) : Bool := u.any fun b => b

/-- The first bit, `false` on the empty word. -/
def firstBit : List Bool → Bool
  | [] => false
  | b :: _ => b

/-- Consecutive blocks of `L` bits, at most `fuel` of them. -/
def chunksAux (L : Nat) : Nat → List Bool → List (List Bool)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: w => (b :: w).take L :: chunksAux L fuel ((b :: w).drop L)

/-- The consecutive blocks of `L` bits of a word. -/
def chunks (L : Nat) (w : List Bool) : List (List Bool) := chunksAux L w.length w

/-- The disjunction of a list of rows, starting from `z`. -/
def orRows (z : List Bool) (rows : List (List Bool)) : List Bool := rows.foldl orRow z

/-- A label is reset when one of its `Δ` copies has its bit set; the label bit is copied to all
`Δ` copies. -/
def spread (Δ : Nat) (s : List Bool) : List Bool :=
  ((chunks Δ s).map fun b => b.map fun _ => anyRow b).flatten

/-! ## Sources of the realized graph -/

/-- The recipient rows: each graph row restricted to the active copies `a`. -/
def recRows (a : List Bool) (rows : List (List Bool)) : List (List Bool) := rows.map (andRow a)

/-- The balanced sources: active, with exactly `Δ` active recipients. -/
def balRow (Δ : Nat) (a : List Bool) (recs : List (List Bool)) : List Bool :=
  List.zipWith (fun ah r => ah && decide (countRow r = Δ)) a recs

/-- The big sources: active, with at least `cap` active recipients (`B * Δ < card`). -/
def bigRow (cap : Nat) (a : List Bool) (recs : List (List Bool)) : List Bool :=
  List.zipWith (fun ah r => ah && decide (cap ≤ countRow r)) a recs

/-! ## The balanced branch -/

/-- The source `x = (index, candidate bit, recipient row)` meets no other candidate. -/
def conflictFree (items : List (Nat × Bool × List Bool)) (x : Nat × Bool × List Bool) : Bool :=
  items.all fun y => !(y.2.1 && !decide (y.1 = x.1)) || !anyRow (andRow x.2.2 y.2.2)

/-- The selected sources among the candidates `cand` (raw and balanced). -/
def selBal (cand : List Bool) (recs : List (List Bool)) : List Bool :=
  let items := (List.range recs.length).zip (cand.zip recs)
  items.map fun x => x.2.1 && conflictFree items x

/-- The erased copies: the recipients of the selected sources. -/
def erasedBal (N : Nat) (sel : List Bool) (recs : List (List Bool)) : List Bool :=
  orRows (List.replicate N false) (List.zipWith maskRow sel recs)

/-! ## The unbalanced branch -/

/-- The fired part of the block `blk = none bit :: some row` of a source with bits `ah` (active),
`bh` (balanced) and `gh` (big). -/
def fireRow (ah bh gh : Bool) (blk : List Bool) : List Bool :=
  blk.tail.map fun s => ah && !bh && ((gh && s) || (!gh && firstBit blk))

/-- Per source, the copies erased by its fired actions. -/
def unbalFire (a bal big : List Bool) (recs blks : List (List Bool)) : List (List Bool) :=
  List.zipWith (fun x y => andRow y.1 (fireRow x.1 x.2.1 x.2.2 y.2)) (a.zip (bal.zip big))
    (recs.zip blks)

/-- The sources whose site is reset: the big sources and the fired `none` actions. -/
def unbalSites (a bal big : List Bool) (blks : List (List Bool)) : List Bool :=
  List.zipWith (fun x blk => x.2.2 || (x.1 && !x.2.1 && firstBit blk)) (a.zip (bal.zip big)) blks

/-! ## The successor state word -/

/-- `refill` and `keep` with erased copies `E` and reset sources `S` on the state word `w` with
`N` copies per row, with the fallback of `applyDraw`. -/
def succCore (N Δ : Nat) (w E S : List Bool) : List Bool :=
  let a := w.take N
  let R := spread Δ S
  let V := orRow (andRow a (notRow E)) R
  let K := andRow (notRow E) (notRow R)
  if Δ ≤ countRow V then V ++ ((chunks N (w.drop N)).map fun o => andRow o K).flatten else w

/-- The successor state word of a balanced sample `raw`. -/
def succBal (m Δ cap : Nat) (w gw raw : List Bool) : List Bool :=
  let N := m * Δ
  let a := w.take N
  let recs := recRows a (chunks N gw)
  let bal := balRow Δ a recs
  let big := bigRow cap a recs
  let sel := selBal (andRow raw bal) recs
  succCore N Δ w (erasedBal N sel recs) (orRow big sel)

/-- The successor state word of an unbalanced sample `uw`. -/
def succUnbal (m Δ cap : Nat) (w gw uw : List Bool) : List Bool :=
  let N := m * Δ
  let a := w.take N
  let recs := recRows a (chunks N gw)
  let bal := balRow Δ a recs
  let big := bigRow cap a recs
  let blks := chunks (N + 1) uw
  succCore N Δ w (orRows (List.replicate N false) (unbalFire a bal big recs blks))
    (unbalSites a bal big blks)

/-- The successor state word of a tagged sample word. -/
def succWord (m Δ cap : Nat) (w gw : List Bool) : List Bool → List Bool
  | false :: raw => succBal m Δ cap w gw raw
  | true :: uw => succUnbal m Δ cap w gw uw
  | [] => w

/-! ## The atoms of one executed branch -/

/-- The atoms of the inner law of `orderedRound` for one graph, from the encoded balanced and
unbalanced branch laws: weight `q / 2 * 1` and the successor state word, balanced atoms first. -/
def branchAtoms (m Δ cap : Nat) (w gw : List Bool) (bal unbal : List (ℚ × List Bool)) :
    List (ℚ × List Bool) :=
  bal.map (fun p => (p.1 / 2 * 1, succBal m Δ cap w gw p.2)) ++
    unbal.map (fun p => (p.1 / 2 * 1, succUnbal m Δ cap w gw p.2))

#print axioms graphLayout
#print axioms actionLayout
#print axioms chunks
#print axioms spread
#print axioms selBal
#print axioms succCore
#print axioms succBal
#print axioms succUnbal
#print axioms succWord
#print axioms branchAtoms

end KMeansRuntime.Branch
