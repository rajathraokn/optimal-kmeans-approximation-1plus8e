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

/-- **The table hypothesis of `SamplerRun` from the atoms.** If `atomsOf t (code x)` is the list
of atoms of the round law `step t x` with coded outcomes for every round `t < R`, then the rows
`ticketTableOf (atomsOf t w)` are the coded tables of the round laws. -/
theorem rowsOf_ticketTable {σ : Type*} (code : σ → List Bool) (step : ℕ → σ → Law σ) (R : ℕ)
    (atomsOf : ℕ → List Bool → List (ℚ × List Bool))
    (h : ∀ t < R, ∀ x, atomsOf t (code x) = (step t x).atoms.map fun a => (a.1, code a.2)) :
    ∀ t < R, ∀ x, Ticket.ticketTableOf (atomsOf t (code x)) = Sampler.codedTable code (step t x) := by
  intro t ht x
  rw [h t ht x, codedTable_eq_ticketTableOf]

/-- **Block length of the composed sampler.** On the atoms of a law with coded outcomes, the
sampler's block length, the binary length of the total ticket weight of the table
(`seedBlock_pack` on Lean 4.34.1), equals the length `Nat.log2 (ticketDenOf atoms) + 1` of the
ticket machine's denominator word (`atomDenWord_length` on Lean 4.34.1). This is the number of fair
bits that the project's `drawBlock` reads in one round. -/
theorem ticketTableOf_block_length {σ : Type*} (code : σ → List Bool) (l : Law σ) :
    ((Ticket.ticketTableOf (l.atoms.map fun a => (a.1, code a.2))).map Prod.fst).sum.bits.length =
      Nat.log2 (Ticket.ticketDenOf (l.atoms.map fun a => (a.1, code a.2))) + 1 := by
  rw [← codedTable_eq_ticketTableOf code l, Sampler.codedTable_block_length,
    Ticket.ticketDenOf_map code l.atoms, ← Ticket.ticketDen_eq]

section Program
open KMeansPhysicalCopies KMeansPhysicalCopies.RoundingTable

/-- **Fair bits of one ticket block, for every grid family.** `program_atomDen_bits` of
`ClaudeTicketBridge` is stated for the family `I.budgetedGrids A.plan`; this is the same bound for
every family `grids`, through `grids_block_bits` of `ClaudeSamplerBridge`: the denominator word of
the encoded atoms of a round has at most `programBlockBitsOf Δ K N` bits. -/
theorem grids_atomDen_bits {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε)
    (grids : I.BudgetedGrids A.plan)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)
    (r : ℕ) (hr : r < A.plan.schedule.rounds)
    (u : KMeansPhysicalCopies.State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent))
    (enc : KMeansPhysicalCopies.State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent) →
      List Bool) :
    letI : MetricSpace (Fin I.n) := I.space
    let U := (grids.build G hg).run
    let S := A.plan.schedule
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S (S.threshold A.plan.error)
    Nat.log2 (Ticket.ticketDenOf ((P.step r u).atoms.map fun a => (a.1, enc a.2))) + 1 ≤
      Ticket.programBlockBitsOf (2^A.plan.exponent) (scheduleWidth A.plan.schedule)
        I.encode.length := by
  intro U S P
  rw [Ticket.ticketDenOf_map, ← Ticket.ticketDen_eq, ← Ticket.programBlockBits_eq]
  exact Sampler.grids_block_bits I A grids G hg r hr u

/-- **The table of a round of the program.** Take any grid family, a hard restriction `G`, a round
`r < A.plan.schedule.rounds`, any state `u` and any word encoding `enc` of the states whose words on
the outcomes of the round law have at most `L` bits. The sampler's coded table of the round law is
the ticket table of the encoded atoms, and these atoms have the size
`(programRowsOf Δ N, programWidthOf Δ K N, L)` with `N = I.encode.length`,
`Δ = 2 ^ A.plan.exponent` and `K = scheduleWidth A.plan.schedule`, which is the hypothesis of the
Lean 4.34.1 time bounds of the ticket machines. The sampler's block length on this table is the
length of the ticket machine's denominator word, and it is at most `programBlockBitsOf Δ K N`. -/
theorem program_round_table {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε)
    (grids : I.BudgetedGrids A.plan)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)
    (r : ℕ) (hr : r < A.plan.schedule.rounds)
    (u : KMeansPhysicalCopies.State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent))
    (enc : KMeansPhysicalCopies.State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent) →
      List Bool) (L : ℕ) :
    letI : MetricSpace (Fin I.n) := I.space
    let U := (grids.build G hg).run
    let S := A.plan.schedule
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S (S.threshold A.plan.error)
    (∀ a ∈ (P.step r u).atoms, (enc a.2).length ≤ L) →
    Sampler.codedTable enc (P.step r u) =
        Ticket.ticketTableOf ((P.step r u).atoms.map fun a => (a.1, enc a.2)) ∧
      Ticket.AtomsFit (Ticket.programRowsOf (2^A.plan.exponent) I.encode.length)
        (Ticket.programWidthOf (2^A.plan.exponent) (scheduleWidth A.plan.schedule)
          I.encode.length) L
        ((P.step r u).atoms.map fun a => (a.1, enc a.2)) ∧
      ((Ticket.ticketTableOf ((P.step r u).atoms.map fun a => (a.1, enc a.2))).map
          Prod.fst).sum.bits.length =
        Nat.log2 (Ticket.ticketDenOf ((P.step r u).atoms.map fun a => (a.1, enc a.2))) + 1 ∧
      Nat.log2 (Ticket.ticketDenOf ((P.step r u).atoms.map fun a => (a.1, enc a.2))) + 1 ≤
        Ticket.programBlockBitsOf (2^A.plan.exponent) (scheduleWidth A.plan.schedule)
          I.encode.length := by
  intro U S P hout
  exact ⟨codedTable_eq_ticketTableOf enc (P.step r u),
    Ticket.grids_atomsFit_program I A grids G hg r hr u enc L hout,
    ticketTableOf_block_length enc (P.step r u), grids_atomDen_bits I A grids G hg r hr u enc⟩

end Program

#print axioms codedTable_eq_ticketTableOf
#print axioms rowsOf_ticketTable
#print axioms ticketTableOf_block_length
#print axioms grids_atomDen_bits
#print axioms program_round_table

end KMeansRuntime.Compose
