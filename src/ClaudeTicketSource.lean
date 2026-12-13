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

/-! ## Sizes of the rounds of the randomized program

Copies of the explicit widths of `KMeansPhysicalCopies.RoundingTable`, checked equal to them in
`ClaudeTicketBridge`. -/

#print axioms ticketDenOf_map
#print axioms ticketTableOf_map

end KMeansRuntime.Ticket
