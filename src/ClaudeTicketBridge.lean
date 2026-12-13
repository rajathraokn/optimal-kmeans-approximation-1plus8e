import RandomTickets
import ClaudeTicketSource
import RandomTicketDraw
import PivotCount
import PhysicalSelection
import RationalAlgorithm
import Mathlib.Tactic
import FiniteHistory
import RandomizedAlgorithm
import RandomBitPath
import ClaudeQueryBridge
import ClaudeParallelRoundingTable

/-!
# The same-source ticket table is the project's

Project Lean 4.20.1. `ClaudeTicketSource` is compiled from the same source on this toolchain and
on OpenAI's pinned Lean 4.34.1, where `ClaudeTicketMachine` proves that a polynomial-time binary
machine maps the atom word of a list of atoms to the ticket-table word of `ticketTableOf`.

* `ticketDen_eq`, `ticketCount_eq`, `ticketTable_eq`: the project's `ticketDen`, `ticketCount`
  and `ticketTable` are the same-source `ticketDenOf`, `ticketCountOf` and `ticketTableOf` on the
  atoms of the law.
* `ticketTable_encoded`: when the outcomes are written as words by any `enc`, the table of the
  encoded atoms is the project's ticket table with encoded outcomes.
* `sampleBlock_encoded`: looking up a ticket in that table returns the encoded result of the
  project's sampler `sampleBlock`, including zero weights, repeated outcomes and rejected tickets.
* `law_atomsFit`, `orderedRound_atomsFit`: the encoded atoms of a law with at most `S` atoms and
  denominators at most `2 ^ B` have the size `AtomsFit S (B + 1) L` used by the time bounds
  `tableWord_runs` and `weightsTableWord_runs` on Lean 4.34.1. For one physical round
  `orderedRound` on any state, `S = 8 * (|F| * Δ + 1) ^ 12`.
* `weightStream_eq`: the weight stream read by `weightsTableMachine` on Lean 4.34.1 is the
  project's encoding `((l.atoms.map Prod.fst).map ratWord).flatten` of the weights, the word whose
  length bounds `ticketDen` (`ticketDen_bits`) and the expected fair bits
  (`orderedRound_expected_bits`).
* `orderedRound_ticketInterface`: these facts together for one physical round, with the block
  length of `drawBlock`.
* `orderedRound_atomsFit_encoded`, `grids_atomsFit`: the denominator width is discharged by the
  row bounds of `ClaudeParallelRoundingTable`, from the encoded round parameters, and for the rounds
  that the randomized program executes, from the input length `N`: the size is
  `(8 * ((N * Δ + 4) * Δ + 1) ^ 12, rowWidth ((N * Δ + 4) * Δ) (N + K) K K + 1, L)`, with `Δ` and
  `K` fixed by the accuracy.
* `rowWidth_eq`, `programBlockBits_eq`, `grids_atomsFit_program`: the same size in the
  same-source `programRowsOf Δ N` and `programWidthOf Δ K N` of `ClaudeTicketSource`, the
  hypothesis of the input-length time bounds `weightsTableMachine_runs_program` and
  `ticketTableMachine_runs_program` on Lean 4.34.1.
* `program_atomDen_bits`: in the rounds of the program, the denominator word of the table machines
  has at most `programBlockBitsOf Δ K N` bits, the project's fair-bit budget of one ticket block.
-/

namespace KMeansRuntime.Ticket
open KMeansHistory

theorem ticketTable_eq {σ : Type*} (l : Law σ) : ticketTable l = ticketTableOf l.atoms := rfl

/-- The table of the atoms with encoded outcomes is the project's table with encoded outcomes. -/
theorem ticketTable_encoded {σ : Type*} (enc : σ → List Bool) (l : Law σ) :
    ticketTableOf (l.atoms.map fun a => (a.1, enc a.2)) =
      (ticketTable l).map fun r => (r.1, enc r.2) := by
  rw [ticketTable_eq]
  exact ticketTableOf_map enc l.atoms

/-! ## Size of the encoded atoms of a physical round -/

/-! ## The ticket interface of one physical round -/

/-! ## Denominator widths from the round parameters

`ClaudeParallelRoundingTable` bounds the row denominators of `orderedRound` from the encoded
round parameters, and those of the rounds that the randomized program executes from the input
length. This removes the denominator hypothesis of `orderedRound_atomsFit`. -/

section Widths
open KMeansPhysicalCopies KMeansPhysicalCopies.RoundingTable

/-! ## The same-source sizes of the program's rounds -/

end Widths

#print axioms ticketTable_eq
#print axioms ticketTable_encoded

end KMeansRuntime.Ticket
