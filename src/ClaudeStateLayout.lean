/-!
# The bit layout of the physical state words

Same-source file, compiled with OpenAI's pinned Lean 4.34.1 and with the project's Lean 4.20.1. It
imports nothing beyond Lean's core library.

The project's state word `KMeansRuntime.StateWord.stateWord u` of a physical state
`u : KMeansPhysicalCopies.State (Fin m) (Fin n) Δ` (file `formal-endpoint/ClaudeStateWord.lean`)
is the layout below of the bits `stateBit u i (f, j)`: row `0` holds the active copies and row
`c + 1` the old copies of client `c`, and inside a row the `Δ` bits of the copies of label `f`
follow those of label `f - 1` (`ClaudeStateLayoutBridge.stateWord_eq_layout`).

* `rowLayout m Δ bit`: one row, `m` blocks of `Δ` bits.
* `stateLayout n m Δ bit`: the `n + 1` rows one after the other.
* `copyIndex m Δ i f j = i * (m * Δ) + (f * Δ + j)`: the position of the bit of row `i`, label `f`
  and copy `j` in the state word.

Machines on Lean 4.34.1 read and write state words through these definitions only.
-/

namespace KMeansRuntime.Layout

/-- One row of a state word: the membership bits of the `Δ` copies of each of the `m` labels,
label after label. -/
def rowLayout (m Δ : Nat) (bit : Fin m → Fin Δ → Bool) : List Bool :=
  (List.ofFn fun f => List.ofFn fun j => bit f j).flatten

/-- A state word: the rows `0, ..., n` one after the other. -/
def stateLayout (n m Δ : Nat) (bit : Fin (n + 1) → Fin m → Fin Δ → Bool) : List Bool :=
  (List.ofFn fun i => rowLayout m Δ (bit i)).flatten

/-- The position of the bit of row `i`, label `f` and copy `j` in a state word. -/
def copyIndex (m Δ i f j : Nat) : Nat := i * (m * Δ) + (f * Δ + j)

/-- The active row of a state word with `m` labels and `Δ` copies per label. -/
def activeRow (m Δ : Nat) (w : List Bool) : List Bool := w.take (m * Δ)

/-- The old row of client `c` in a state word with `m` labels and `Δ` copies per label. -/
def oldRow (m Δ c : Nat) (w : List Bool) : List Bool := (w.drop ((c + 1) * (m * Δ))).take (m * Δ)

end KMeansRuntime.Layout
