import RandomTickets
import ClaudeTicketSource
import ClaudeTicketTableWork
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

theorem ticketDen_eq {σ : Type*} (l : Law σ) : ticketDen l = ticketDenOf l.atoms := rfl

theorem ticketCount_eq (D : ℕ) (q : ℚ) : ticketCount D q = ticketCountOf D q := rfl

theorem ticketTable_eq {σ : Type*} (l : Law σ) : ticketTable l = ticketTableOf l.atoms := rfl

/-- The table of the atoms with encoded outcomes is the project's table with encoded outcomes. -/
theorem ticketTable_encoded {σ : Type*} (enc : σ → List Bool) (l : Law σ) :
    ticketTableOf (l.atoms.map fun a => (a.1, enc a.2)) =
      (ticketTable l).map fun r => (r.1, enc r.2) := by
  rw [ticketTable_eq]
  exact ticketTableOf_map enc l.atoms

/-- Rewriting the outcomes of a table commutes with the ticket lookup. -/
theorem ticketAt_map {σ τ : Type*} (f : σ → τ) (xs : List (ℕ × σ)) (v : ℕ) :
    ticketAt (xs.map fun r => (r.1, f r.2)) v = (ticketAt xs v).map f := by
  induction xs generalizing v with
  | nil => rfl
  | cons r xs ih =>
    obtain ⟨w, a⟩ := r
    by_cases h : v < w
    · simp [ticketAt, h]
    · simp [ticketAt, h, ih]

/-- Every ticket of the table built from the encoded atoms selects the encoded result of the
project's sampler. -/
theorem sampleBlock_encoded {σ : Type*} (enc : σ → List Bool) (l : Law σ) (v : ℕ) :
    ticketAt (ticketTableOf (l.atoms.map fun a => (a.1, enc a.2))) v =
      (sampleBlock l v).map enc := by
  rw [ticketTable_encoded, ticketAt_map]
  rfl

/-! ## Size of the encoded atoms of a physical round -/

/-- The encoded atoms of a law with at most `S` atoms, denominators at most `2 ^ B` and outcome
words of at most `L` bits have size `(S, B + 1, L)`: in a law every numerator is at most its
denominator. -/
theorem law_atomsFit {σ : Type*} (l : Law σ) (enc : σ → List Bool) (S B L : ℕ)
    (rows : l.atoms.length ≤ S) (den : ∀ a ∈ l.atoms, a.1.den ≤ 2 ^ B)
    (out : ∀ a ∈ l.atoms, (enc a.2).length ≤ L) :
    AtomsFit S (B + 1) L (l.atoms.map fun a => (a.1, enc a.2)) := by
  have grow : 2 ^ B < 2 ^ (B + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self B)
  refine ⟨by simpa only [List.length_map] using rows, ?_⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact ⟨lt_of_le_of_lt ((TicketBits.law_num_le_den l b hb).trans (den b hb)) grow,
    lt_of_le_of_lt (den b hb) grow, out b hb⟩

/-- **The physical transition.** On any state, the encoded atoms of one physical round have size
`(8 * (|F| * Δ + 1) ^ 12, B + 1, L)`, given atom denominators at most `2 ^ B` and outcome words of
at most `L` bits. On Lean 4.34.1, `tableWord_runs` and `weightsTableWord_runs` then bound the steps
of the ticket-table machines on this round by a fixed polynomial in
`8 * (|F| * Δ + 1) ^ 12 + B + 1 + L`. -/
theorem orderedRound_atomsFit {F X : Type*} {Δ : ℕ} [LinearOrder F] [Fintype F]
    (s : KMeansPhysicalCopies.State F X Δ) (geom : KMeansPhysicalCopies.Geometry F)
    (clock : KMeansPhysicalCopies.Clock Δ)
    (threshold : KMeansPhysicalCopies.State F X Δ → KMeansPhysicalCopies.Graph F Δ → ℚ)
    (enc : KMeansPhysicalCopies.State F X Δ → List Bool) (B L : ℕ)
    (den : ∀ a ∈ (KMeansPhysicalCopies.orderedRound s geom clock threshold).atoms,
      a.1.den ≤ 2 ^ B)
    (out : ∀ a ∈ (KMeansPhysicalCopies.orderedRound s geom clock threshold).atoms,
      (enc a.2).length ≤ L) :
    AtomsFit (8 * (Fintype.card F * Δ + 1) ^ 12) (B + 1) L
      ((KMeansPhysicalCopies.orderedRound s geom clock threshold).atoms.map
        fun a => (a.1, enc a.2)) :=
  law_atomsFit _ enc _ B L (KMeansPhysicalCopies.orderedRound_rows s geom clock threshold) den out

/-- The weight stream of the encoded atoms, written with the same-source `ratWord` of
`ClaudeQueryInput`, is the project's encoding of the weights of the law. -/
theorem weightStream_eq {σ : Type*} (l : Law σ) (enc : σ → List Bool) :
    (((l.atoms.map fun a => (a.1, enc a.2)).map Prod.fst).map KMeansLP.QueryInput.ratWord).flatten =
      ((l.atoms.map Prod.fst).map KMeansHistory.ratWord).flatten := by
  rw [KMeansLP.QueryBridge.ratWord_eq]
  simp only [List.map_map, Function.comp_def]

/-! ## The ticket interface of one physical round -/

/-- **Ticket interface of one physical round.** Let `l` be the physical round `orderedRound` on any
state, `enc` any word encoding of the states, and `atoms = l.atoms.map (a.1, enc a.2)` its encoded
atoms. If the atom denominators are at most `2 ^ B` and the encoded states have at most `L` bits:

1. `atoms` has the size `AtomsFit (8 * (|F| * Δ + 1) ^ 12) (B + 1) L` of the time bounds
   `tableWord_runs`, `weightsTableWord_runs` and `withTableWord_runs` on Lean 4.34.1;
2. the table `ticketTableOf atoms`, whose word those machines output, is the project's
   `ticketTable l` with encoded outcomes;
3. every ticket of that table selects the encoded result of the project's sampler `sampleBlock l`;
4. the block length `Nat.log2 (ticketDenOf atoms) + 1`, which is the length of the denominator
   word of `atomDenWord_length` on Lean 4.34.1, is the block length of `drawBlock` on `l`;
5. the weight stream of `atoms`, the first component of `weightStreamWord atoms`, is the
   project's encoding of the weights of `l`. -/
theorem orderedRound_ticketInterface {F X : Type*} {Δ : ℕ} [LinearOrder F] [Fintype F]
    (s : KMeansPhysicalCopies.State F X Δ) (geom : KMeansPhysicalCopies.Geometry F)
    (clock : KMeansPhysicalCopies.Clock Δ)
    (threshold : KMeansPhysicalCopies.State F X Δ → KMeansPhysicalCopies.Graph F Δ → ℚ)
    (enc : KMeansPhysicalCopies.State F X Δ → List Bool) (B L : ℕ)
    (den : ∀ a ∈ (KMeansPhysicalCopies.orderedRound s geom clock threshold).atoms,
      a.1.den ≤ 2 ^ B)
    (out : ∀ a ∈ (KMeansPhysicalCopies.orderedRound s geom clock threshold).atoms,
      (enc a.2).length ≤ L) :
    let l := KMeansPhysicalCopies.orderedRound s geom clock threshold
    let atoms := l.atoms.map fun a => (a.1, enc a.2)
    AtomsFit (8 * (Fintype.card F * Δ + 1) ^ 12) (B + 1) L atoms ∧
      ticketTableOf atoms = (ticketTable l).map (fun r => (r.1, enc r.2)) ∧
      (∀ v, ticketAt (ticketTableOf atoms) v = (sampleBlock l v).map enc) ∧
      Nat.log2 (ticketDenOf atoms) + 1 = Nat.log2 (ticketDen l) + 1 ∧
      ((atoms.map Prod.fst).map KMeansLP.QueryInput.ratWord).flatten =
        ((l.atoms.map Prod.fst).map ratWord).flatten := by
  intro l atoms
  refine ⟨orderedRound_atomsFit s geom clock threshold enc B L den out,
    ticketTable_encoded enc l, fun v => sampleBlock_encoded enc l v, ?_, weightStream_eq l enc⟩
  rw [ticketDenOf_map, ticketDen_eq]

/-! ## Denominator widths from the round parameters

`ClaudeParallelRoundingTable` bounds the row denominators of `orderedRound` from the encoded
round parameters, and those of the rounds that the randomized program executes from the input
length. This removes the denominator hypothesis of `orderedRound_atomsFit`. -/

section Widths
open KMeansPhysicalCopies KMeansPhysicalCopies.RoundingTable

/-- **Size of the encoded atoms of a physical round, from its parameters.** No denominator
hypothesis: the width `rowWidth (|F| * Δ) (samplerWidth geom clock) |ratWord p| |ratWord φ|`
of `orderedRound_row_den_encoded` is read from the encoded geometry and clock. -/
theorem orderedRound_atomsFit_encoded {F X : Type*} {Δ : ℕ} [LinearOrder F] [Fintype F]
    (s : KMeansPhysicalCopies.State F X Δ) (geom : KMeansPhysicalCopies.Geometry F)
    (clock : KMeansPhysicalCopies.Clock Δ)
    (threshold : KMeansPhysicalCopies.State F X Δ → KMeansPhysicalCopies.Graph F Δ → ℚ)
    (enc : KMeansPhysicalCopies.State F X Δ → List Bool) (L : ℕ)
    (out : ∀ a ∈ (KMeansPhysicalCopies.orderedRound s geom clock threshold).atoms,
      (enc a.2).length ≤ L) :
    AtomsFit (8 * (Fintype.card F * Δ + 1) ^ 12)
      (rowWidth (Fintype.card F * Δ) (samplerWidth geom clock) (ratWord clock.p).length
        (ratWord clock.φ).length + 1) L
      ((KMeansPhysicalCopies.orderedRound s geom clock threshold).atoms.map
        fun a => (a.1, enc a.2)) :=
  orderedRound_atomsFit s geom clock threshold enc _ L
    (orderedRound_row_den_encoded s geom clock threshold) out

/-- **Size of the encoded atoms in the rounds the program executes.** Take any grid family
`grids` (the program `MetricInput.restrictedWithBlocks` uses `I.budgetedGrids A.plan`), a hard
restriction `G`, a round `r < A.plan.schedule.rounds`, any state `u` of that round, and any word
encoding `enc` of the states whose words on the atoms of `P.step r u` have at most `L` bits. With
`N = I.encode.length`, `Δ = 2 ^ A.plan.exponent` and `K = scheduleWidth A.plan.schedule`, the
encoded atoms of the round law `P.step r u` have size
`(8 * ((N * Δ + 4) * Δ + 1) ^ 12, rowWidth ((N * Δ + 4) * Δ) (N + K) K K + 1, L)`.
For a fixed accuracy `Δ` and `K` are constants, so both widths are polynomials in `N`. With
`tableWord_runs` on Lean 4.34.1, the ticket-table word of every such round is built within
`ticketTime.eval` of their sum plus `L` steps. -/
theorem grids_atomsFit {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε)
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
    AtomsFit (8 * ((I.encode.length * 2^A.plan.exponent + 4) * 2^A.plan.exponent + 1) ^ 12)
      (rowWidth ((I.encode.length * 2^A.plan.exponent + 4) * 2^A.plan.exponent)
        (I.encode.length + scheduleWidth A.plan.schedule) (scheduleWidth A.plan.schedule)
        (scheduleWidth A.plan.schedule) + 1) L
      ((P.step r u).atoms.map fun a => (a.1, enc a.2)) := by
  intro U S P out
  letI : MetricSpace (Fin I.n) := I.space
  have up {n m : ℕ} (h : n ≤ m) : 2^n ≤ 2^m := Nat.pow_le_pow_right (by decide) h
  have hk : I.k ≤ I.encode.length := I.capacity.trans
    ((show I.facilities.card ≤ I.n by simpa using Finset.card_le_univ I.facilities).trans
      I.dimension_length)
  have count : Fintype.card (Fin (grids.count G)) * 2^A.plan.exponent ≤
      (I.encode.length * 2^A.plan.exponent + 4) * 2^A.plan.exponent := by
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((grids.bound G).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 4))
  obtain ⟨wτ, wp, wφ, wΔ⟩ := scheduleWidth_spec A.plan.schedule r hr
  have side : scheduleWidth A.plan.schedule ≤ I.encode.length + scheduleWidth A.plan.schedule :=
    Nat.le_add_left _ _
  have hd : ∀ a b, ((U.geometry I.d (fun _ _ => rfl)).d a b).num.natAbs ≤
      2^(I.encode.length + scheduleWidth A.plan.schedule) ∧
      ((U.geometry I.d (fun _ _ => rfl)).d a b).den ≤
      2^(I.encode.length + scheduleWidth A.plan.schedule) := by
    intro a b
    have h := input_distance_width I U.site (U.geometry I.d (fun _ _ => rfl)) (fun _ _ => rfl) a b
    exact ⟨h.1.trans (up (Nat.le_add_right _ _)), h.2.trans (up (Nat.le_add_right _ _))⟩
  have ht : (S.clock r).τ.num.natAbs ≤ 2^(I.encode.length + scheduleWidth A.plan.schedule) ∧
      (S.clock r).τ.den ≤ 2^(I.encode.length + scheduleWidth A.plan.schedule) :=
    ⟨(rat_fits_encoding _).1.trans (up (wτ.trans side)),
      (rat_fits_encoding _).2.trans (up (wτ.trans side))⟩
  have hΔ : 2^A.plan.exponent ≤ 2^(I.encode.length + scheduleWidth A.plan.schedule) :=
    (nat_fits_encoding _).le.trans (up (wΔ.trans side))
  have den : ∀ z ∈ (P.step r u).atoms, z.1.den ≤
      2^(rowWidth ((I.encode.length * 2^A.plan.exponent + 4) * 2^A.plan.exponent)
        (I.encode.length + scheduleWidth A.plan.schedule) (scheduleWidth A.plan.schedule)
        (scheduleWidth A.plan.schedule)) := by
    intro z hz
    dsimp only [P, PreparedRun.orderedPlan] at hz
    have row := orderedRound_row_den u (U.geometry I.d (fun _ _ => rfl)) (S.clock r) _
      (I.encode.length + scheduleWidth A.plan.schedule) (scheduleWidth A.plan.schedule)
      (scheduleWidth A.plan.schedule) hd ht hΔ ((rat_fits_encoding _).2.trans (up wp))
      ((rat_fits_encoding _).2.trans (up wφ)) z hz
    exact row.trans (up (rowWidth_mono count le_rfl le_rfl le_rfl))
  have rows : (P.step r u).atoms.length ≤
      8 * ((I.encode.length * 2^A.plan.exponent + 4) * 2^A.plan.exponent + 1) ^ 12 := by
    dsimp only [P, PreparedRun.orderedPlan]
    exact (KMeansPhysicalCopies.orderedRound_rows u _ _ _).trans
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right count 1) 12))
  exact law_atomsFit (P.step r u) enc _ _ L rows den out

/-! ## The same-source sizes of the program's rounds -/

theorem rowWidth_eq (u w x y : ℕ) : rowWidth u w x y = rowWidthOf u w x y := rfl

theorem programBlockBits_eq (Δ K N : ℕ) : programBlockBits Δ K N = programBlockBitsOf Δ K N := rfl

/-- **Size of the encoded atoms in the rounds the program executes, in the same-source sizes.**
`grids_atomsFit` with the size `(programRowsOf Δ N, programWidthOf Δ K N, L)`, where
`N = I.encode.length`, `Δ = 2 ^ A.plan.exponent` and `K = scheduleWidth A.plan.schedule`. This is
the hypothesis of `weightsTableMachine_runs_program` and `ticketTableMachine_runs_program` on
Lean 4.34.1, which bound the steps of the table machines on such a round by
`(programWeightsTime Δ K L).eval N` and `(programTicketTime Δ K L).eval N`. -/
theorem grids_atomsFit_program {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε)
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
    AtomsFit (programRowsOf (2^A.plan.exponent) I.encode.length)
      (programWidthOf (2^A.plan.exponent) (scheduleWidth A.plan.schedule) I.encode.length) L
      ((P.step r u).atoms.map fun a => (a.1, enc a.2)) :=
  grids_atomsFit I A grids G hg r hr u enc L

/-- **Fair bits of one ticket block in the rounds the program executes.** For the rounds of
`MetricInput.restrictedWithBlocks` (grid family `I.budgetedGrids A.plan`), the denominator word
of the table machines, which has `Nat.log2 (ticketDenOf atoms) + 1` bits (`atomDenWord_length` on
Lean 4.34.1), is at most the project's block budget `programBlockBits Δ K N`
(`program_block_bits`), written with the same-source `programBlockBitsOf`. -/
theorem program_atomDen_bits {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)
    (r : ℕ) (hr : r < A.plan.schedule.rounds)
    (u : KMeansPhysicalCopies.State (Fin ((I.budgetedGrids A.plan).count G)) (Fin I.n)
      (2^A.plan.exponent))
    (enc : KMeansPhysicalCopies.State (Fin ((I.budgetedGrids A.plan).count G)) (Fin I.n)
      (2^A.plan.exponent) → List Bool) :
    letI : MetricSpace (Fin I.n) := I.space
    let U := ((I.budgetedGrids A.plan).build G hg).run
    let S := A.plan.schedule
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S (S.threshold A.plan.error)
    Nat.log2 (ticketDenOf ((P.step r u).atoms.map fun a => (a.1, enc a.2))) + 1 ≤
      programBlockBitsOf (2^A.plan.exponent) (scheduleWidth A.plan.schedule) I.encode.length := by
  intro U S P
  rw [ticketDenOf_map, ← ticketDen_eq, ← programBlockBits_eq]
  exact program_block_bits I A G hg r hr u

end Widths

#print axioms ticketDen_eq
#print axioms ticketCount_eq
#print axioms ticketTable_eq
#print axioms ticketTable_encoded
#print axioms sampleBlock_encoded
#print axioms law_atomsFit
#print axioms orderedRound_atomsFit
#print axioms weightStream_eq
#print axioms orderedRound_ticketInterface
#print axioms orderedRound_atomsFit_encoded
#print axioms grids_atomsFit
#print axioms rowWidth_eq
#print axioms programBlockBits_eq
#print axioms grids_atomsFit_program
#print axioms program_atomDen_bits

end KMeansRuntime.Ticket
