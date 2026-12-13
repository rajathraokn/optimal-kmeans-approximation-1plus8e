import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.Rat.Defs

/-!
# Integer ticket weights of a list of atoms

Toolchain-neutral source, checked with OpenAI's pinned Lean 4.34.1 and with the project's
Lean 4.20.1. It imports two Mathlib modules present on both toolchains.

The definitions copy `KMeansHistory.ticketDen`, `KMeansHistory.ticketCount` and
`KMeansHistory.ticketTable` of `RandomTickets.lean` on the atom list of a law:

* `ticketDenOf atoms` is the product of the denominators of the atom weights;
* `ticketCountOf D q = q.num.natAbs * (D / q.den)` is the integer ticket weight of `q`;
* `ticketTableOf atoms` pairs every outcome with its integer ticket weight;
* `AtomsFit S B L atoms` bounds the number of atoms, the bits of the weights and the outcome words;
* `rowWidthOf` and its parts copy the explicit widths of `KMeansPhysicalCopies.RoundingTable`
  (`ClaudeParallelRoundingTable.lean`), and `programRowsOf`, `programWidthOf` and
  `programBlockBitsOf` are the sizes of the rounds of the randomized program on an input of
  length `N`.

The binary machine of `ClaudeTicketMachine` (Lean 4.34.1) computes `ticketTableOf` on encoded
atoms; `ClaudeTicketBridge` (Lean 4.20.1) identifies these definitions with the project's.
-/

namespace KMeansRuntime.Ticket

/-- The common ticket denominator: the product of the denominators of the atom weights. -/
def ticketDenOf {α : Type*} (atoms : List (ℚ × α)) : ℕ :=
  ((atoms.map Prod.fst).map Rat.den).prod

/-- The integer ticket weight of a weight `q` on the common denominator `D`. -/
def ticketCountOf (D : ℕ) (q : ℚ) : ℕ := q.num.natAbs * (D / q.den)

/-- The ticket table: every outcome with its integer ticket weight, in atom order. -/
def ticketTableOf {α : Type*} (atoms : List (ℚ × α)) : List (ℕ × α) :=
  atoms.map fun x => (ticketCountOf (ticketDenOf atoms) x.1, x.2)

/-- Rewriting the outcomes, for example writing them as words, keeps the denominator. -/
theorem ticketDenOf_map {α β : Type*} (f : α → β) (atoms : List (ℚ × α)) :
    ticketDenOf (atoms.map fun a => (a.1, f a.2)) = ticketDenOf atoms := by
  simp only [ticketDenOf, List.map_map, Function.comp_def]

/-- Rewriting the outcomes commutes with building the ticket table. -/
theorem ticketTableOf_map {α β : Type*} (f : α → β) (atoms : List (ℚ × α)) :
    ticketTableOf (atoms.map fun a => (a.1, f a.2)) =
      (ticketTableOf atoms).map fun r => (r.1, f r.2) := by
  simp only [ticketTableOf, ticketDenOf_map, List.map_map, Function.comp_def]

/-- Size of a list of atoms with outcome words: at most `S` atoms, numerator magnitudes and
denominators of the weights below `2 ^ B`, and outcome words of at most `L` bits. The running time
of the table machines of `ClaudeTicketMachine` is bounded by a fixed polynomial in `S + B + L`. -/
def AtomsFit (S B L : ℕ) (atoms : List (ℚ × List Bool)) : Prop :=
  atoms.length ≤ S ∧ ∀ a ∈ atoms, a.1.num.natAbs < 2 ^ B ∧ a.1.den < 2 ^ B ∧ a.2.length ≤ L

/-! ## Sizes of the rounds of the randomized program

Copies of the explicit widths of `KMeansPhysicalCopies.RoundingTable`, checked equal to them in
`ClaudeTicketBridge`. -/

/-- Copy of `KMeansPhysicalCopies.RoundingTable.trialWidth`. -/
def trialWidthOf (c w : ℕ) : ℕ :=
  32*(8*(c+2)*(w+2) + c*(w+8*(c+2)*(w+2)+w) + c + w + 2 + 1)

/-- Copy of `KMeansPhysicalCopies.RoundingTable.nodeWidth`. -/
def nodeWidthOf (c w : ℕ) : ℕ := w + trialWidthOf c w + w

/-- Copy of `KMeansPhysicalCopies.RoundingTable.graphWidth`. -/
def graphWidthOf (c b : ℕ) : ℕ := c*(c*b+2*((1+c*c)^2+1)^2)

/-- Copy of `KMeansPhysicalCopies.RoundingTable.branchWidth`. -/
def branchWidthOf (x y t : ℕ) : ℕ := t*(x+y+2*((1+t)^4+1)^2)

/-- Copy of `KMeansPhysicalCopies.RoundingTable.triggerWidth`. -/
def triggerWidthOf (u x y : ℕ) : ℕ := 1 + branchWidthOf x y u + branchWidthOf x y (u*(u+1))

/-- Copy of `KMeansPhysicalCopies.RoundingTable.rowWidth`. -/
def rowWidthOf (u w x y : ℕ) : ℕ := graphWidthOf u (nodeWidthOf u w) + triggerWidthOf u x y

/-- Bound on the number of atoms of one round of the randomized program on an input of length
`N`, when the accuracy fixes the degree `Δ`. -/
def programRowsOf (Δ N : ℕ) : ℕ := 8*((N*Δ+4)*Δ+1)^12

/-- Bit bound `B` of `AtomsFit` for the weights of one round of the randomized program on an input
of length `N`, when the accuracy fixes the degree `Δ` and the clock width `K`. -/
def programWidthOf (Δ K N : ℕ) : ℕ := rowWidthOf ((N*Δ+4)*Δ) (N+K) K K + 1

/-- Copy of `KMeansPhysicalCopies.RoundingTable.programBlockBits`, the fair bits of one ticket
block of a round of the randomized program. -/
def programBlockBitsOf (Δ K N : ℕ) : ℕ :=
  8*((N*Δ+4)*Δ+1)^12 * rowWidthOf ((N*Δ+4)*Δ) (N+K) K K + 1

#print axioms ticketDenOf_map
#print axioms ticketTableOf_map

end KMeansRuntime.Ticket
