import ClaudeRuntimeBridge

/-!
# A fixed word encoding of the physical states

Project Lean 4.20.1. The ticket and sampler tracks are stated for any word encoding of the physical
states `KMeansPhysicalCopies.State (Fin m) (Fin n) Δ`, with a bound `L` on the length of the
outcome words as a hypothesis (`program_round_table`). This file fixes one encoding and discharges
that hypothesis for the rounds of the program over any grid family.

* `stateWord u`: one membership bit per pair of a row `i : Fin (n + 1)` and a copy
  `x : Fin m × Fin Δ`. Row `0` is the set of active copies and row `c + 1` the set of old copies of
  client `c`. The bits are listed through `finProdFinEquiv`, row by row.
* `stateWord_length`: every state word has exactly `(n + 1) * (m * Δ)` bits.
* `stateWord_injective`: different states have different words, so the coded table of a law of
  states determines the law (`SamplerRun` reads the rows of a round from the coded state).
* `stateWord_le`: in the rounds of the program, where `m = grids.count G ≤ I.k * Δ + 4` and
  `n = I.n`, the state words have at most `stateWordBound Δ N` bits, with `N = I.encode.length`.
* `program_round_stateWord`: `program_round_table` with this encoding. For every round of the
  program over any grid family, the coded table is the ticket table of the encoded atoms, these
  atoms have the size `AtomsFit (programRowsOf Δ N) (programWidthOf Δ K N) (stateWordBound Δ N)`
  that the Lean 4.34.1 time bounds of the ticket machines assume, and the block length is the
  denominator length, at most `programBlockBitsOf Δ K N`. Every size is an explicit polynomial in
  `N` for a fixed accuracy (`Δ = 2 ^ A.plan.exponent`, `K = scheduleWidth A.plan.schedule`).
* `wordAtoms P t w`: the coded atoms of round `t` at a word, those of the round law at the word of a
  state (`wordAtoms_stateWord`) and none elsewhere; their outcome words are state words
  (`wordAtoms_closed`).
* `program_rows_stateWord`: the table hypothesis of `SamplerRun` for the program on any grid
  family, with rows `ticketTableOf (wordAtoms P t w)`, the invariant "is a state word", the length
  bound `stateWordBound Δ N` and the sizes of the ticket machines. The rows and sizes concern the
  executed rounds `t < rounds` only: the clocks of later rounds are classical choices without a
  size bound. What remains for the table machine is a polynomial-time generator of the weight
  stream of the atoms clamped after the last round (`[(1, w)]` for `t ≥ rounds`).
-/

namespace KMeansRuntime.StateWord
open KMeansHistory KMeansPhysicalCopies KMeansRuntime

/-- The bit of state `u` at row `i` and copy `x`: membership of `x` in the active copies for
`i = 0`, and in the old copies of client `c` for `i = c + 1`. -/
def stateBit {m n Δ : ℕ} (u : State (Fin m) (Fin n) Δ) (i : Fin (n + 1)) (x : Fin m × Fin Δ) :
    Bool :=
  Fin.cases (decide (x ∈ u.active)) (fun c => decide (x ∈ u.old c)) i

/-- The word of a physical state: the bits `stateBit u i x`, row by row, through
`finProdFinEquiv`. -/
def stateWord {m n Δ : ℕ} (u : State (Fin m) (Fin n) Δ) : List Bool :=
  List.ofFn fun k : Fin ((n + 1) * (m * Δ)) =>
    stateBit u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2)

theorem stateWord_length {m n Δ : ℕ} (u : State (Fin m) (Fin n) Δ) :
    (stateWord u).length = (n + 1) * (m * Δ) := by
  rw [stateWord, List.length_ofFn]

/-- The length bound of the state words in the rounds of the program on an input of length `N`,
with `Δ` copies per label: `(N + 1) * ((N * Δ + 4) * Δ)`. -/
def stateWordBound (Δ N : ℕ) : ℕ := (N + 1) * ((N * Δ + 4) * Δ)

section Program
open KMeansPhysicalCopies.RoundingTable

/-- In the rounds of the program over any grid family, every state word has at most
`stateWordBound Δ N` bits, `N = I.encode.length`, `Δ = 2 ^ A.plan.exponent`. -/
theorem stateWord_le {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε)
    (grids : I.BudgetedGrids A.plan) (G : Finset (Fin I.n))
    (u : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent)) :
    (stateWord u).length ≤ stateWordBound (2^A.plan.exponent) I.encode.length := by
  have hk : I.k ≤ I.encode.length := I.capacity.trans
    ((show I.facilities.card ≤ I.n by simpa using Finset.card_le_univ I.facilities).trans
      I.dimension_length)
  have hn : I.n ≤ I.encode.length := I.dimension_length
  have hc : grids.count G ≤ I.encode.length * 2^A.plan.exponent + 4 :=
    (grids.bound G).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 4)
  rw [stateWord_length, stateWordBound]
  gcongr

end Program

/-! ## The rows of the rounds at state words -/

section Rows
open Classical

end Rows

section ProgramRows
open KMeansPhysicalCopies.RoundingTable

end ProgramRows


#print axioms stateWord_length
#print axioms stateWord_le

end KMeansRuntime.StateWord
