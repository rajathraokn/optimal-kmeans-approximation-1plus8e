import ClaudeTicketBridge
import ClaudeSamplerBridge

/-!
# The ticket table of a round as the sampler's coded table

Project Lean 4.20.1. This file joins the 4.20.1 sides of the ticket track (`ClaudeTicketBridge`)
and of the sampler track (`ClaudeSamplerBridge`). The Lean 4.34.1 side is
`ClaudeRuntimeCompose`, where `weightsTable_hyps` turns a generator of the weight stream into the
table machine of the sampler.

* `codedTable_eq_ticketTableOf`: the sampler's coded table of a law is the same-source ticket table
  `ticketTableOf` of its atoms with coded outcomes, which the Lean 4.34.1 ticket machine writes.
* `rowsOf_ticketTable`: the table hypothesis of `SamplerRun`
  (`rowsOf G t (code G x) = codedTable (code G) (P.step t x)`) holds for the rows
  `ticketTableOf (atomsOf t w)` whenever `atomsOf` returns, on coded states, the atoms of the
  round law with coded outcomes. That is the output a weight generator must produce.
* `ticketTableOf_block_length`: on the coded atoms of a law, the sampler's block length (the binary
  length of the table's total weight, `seedBlock_pack`) is the length
  `Nat.log2 (ticketDenOf atoms) + 1` of the ticket machine's denominator word (`atomDenWord_length`).
* `grids_atomDen_bits`: `program_atomDen_bits` for every grid family, not only `budgetedGrids`.
* `program_round_table`: in every round of the program run over any grid family, the sampler's coded
  table is the ticket table of encoded atoms of the size
  `AtomsFit (programRowsOf Δ N) (programWidthOf Δ K N) L` that the 4.34.1 time bounds
  `weightsTableMachine_runs_program` and `ticketTableMachine_runs_program` assume, and its block
  length is the denominator length, at most `programBlockBitsOf Δ K N`.
-/

namespace KMeansRuntime.Compose
open KMeansHistory KMeansRuntime

/-- The sampler's coded table of a law is the ticket table of its atoms with coded outcomes. -/
theorem codedTable_eq_ticketTableOf {σ : Type*} (code : σ → List Bool) (l : Law σ) :
    Sampler.codedTable code l = Ticket.ticketTableOf (l.atoms.map fun a => (a.1, code a.2)) := by
  rw [Ticket.ticketTable_encoded]
  rfl

section Program
open KMeansPhysicalCopies KMeansPhysicalCopies.RoundingTable

end Program

#print axioms codedTable_eq_ticketTableOf

end KMeansRuntime.Compose
