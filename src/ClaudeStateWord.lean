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

theorem state_ext {F C : Type*} {Δ : ℕ} {u v : State F C Δ} (h1 : u.active = v.active)
    (h2 : u.old = v.old) : u = v := by
  cases u
  cases v
  cases h1
  cases h2
  rfl

theorem stateBit_word {m n Δ : ℕ} {u v : State (Fin m) (Fin n) Δ}
    (h : stateWord u = stateWord v) (i : Fin (n + 1)) (x : Fin m × Fin Δ) :
    stateBit u i x = stateBit v i x := by
  have hf := List.ofFn_injective h
  have := congrFun hf (finProdFinEquiv (i, finProdFinEquiv x))
  simpa only [Equiv.symm_apply_apply] using this

theorem stateWord_injective {m n Δ : ℕ} :
    Function.Injective (stateWord : State (Fin m) (Fin n) Δ → List Bool) := by
  intro u v h
  apply state_ext
  · ext x
    have := stateBit_word h 0 x
    simpa [stateBit] using this
  · funext c
    ext x
    have := stateBit_word h c.succ x
    simpa [stateBit] using this

/-- The length bound of the state words in the rounds of the program on an input of length `N`,
with `Δ` copies per label: `(N + 1) * ((N * Δ + 4) * Δ)`. -/
def stateWordBound (Δ N : ℕ) : ℕ := (N + 1) * ((N * Δ + 4) * Δ)

theorem stateWordBound_mono {Δ N N' : ℕ} (h : N ≤ N') : stateWordBound Δ N ≤ stateWordBound Δ N' := by
  unfold stateWordBound
  gcongr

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

/-- **The table of a round of the program with the fixed state encoding.** `program_round_table`
with `enc = stateWord` and the outcome-length bound `stateWordBound Δ N`: for every grid family,
hard restriction, executed round and state, the sampler's coded table is the ticket table of the
encoded atoms, the atoms have the size `AtomsFit (programRowsOf Δ N) (programWidthOf Δ K N)
(stateWordBound Δ N)`, and the block length is the denominator length, at most
`programBlockBitsOf Δ K N`. -/
theorem program_round_stateWord {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε)
    (grids : I.BudgetedGrids A.plan)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)
    (r : ℕ) (hr : r < A.plan.schedule.rounds)
    (u : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent)) :
    letI : MetricSpace (Fin I.n) := I.space
    let U := (grids.build G hg).run
    let S := A.plan.schedule
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S (S.threshold A.plan.error)
    Sampler.codedTable stateWord (P.step r u) =
        Ticket.ticketTableOf ((P.step r u).atoms.map fun a => (a.1, stateWord a.2)) ∧
      Ticket.AtomsFit (Ticket.programRowsOf (2^A.plan.exponent) I.encode.length)
        (Ticket.programWidthOf (2^A.plan.exponent) (scheduleWidth A.plan.schedule)
          I.encode.length) (stateWordBound (2^A.plan.exponent) I.encode.length)
        ((P.step r u).atoms.map fun a => (a.1, stateWord a.2)) ∧
      ((Ticket.ticketTableOf ((P.step r u).atoms.map fun a => (a.1, stateWord a.2))).map
          Prod.fst).sum.bits.length =
        Nat.log2 (Ticket.ticketDenOf ((P.step r u).atoms.map fun a => (a.1, stateWord a.2))) + 1 ∧
      Nat.log2 (Ticket.ticketDenOf ((P.step r u).atoms.map fun a => (a.1, stateWord a.2))) + 1 ≤
        Ticket.programBlockBitsOf (2^A.plan.exponent) (scheduleWidth A.plan.schedule)
          I.encode.length := by
  intro U S P
  exact Compose.program_round_table I A grids G hg r hr u stateWord
    (stateWordBound (2^A.plan.exponent) I.encode.length)
    (fun a _ => stateWord_le I A grids G a.2)

end Program

/-! ## The rows of the rounds at state words -/

section Rows
open Classical

/-- The coded atoms of round `t` of a plan at a word: the atoms of the round law with coded
outcomes when the word is the word of a state, and no atoms otherwise. On the executed rounds, a
table machine for the sampler writes the weight stream of these atoms. -/
noncomputable def wordAtoms {m n Δ : ℕ} {X : Type*} (P : Plan X (State (Fin m) (Fin n) Δ))
    (t : ℕ) (w : List Bool) : List (ℚ × List Bool) :=
  if h : ∃ x : State (Fin m) (Fin n) Δ, stateWord x = w then
    (P.step t h.choose).atoms.map fun a => (a.1, stateWord a.2)
  else []

theorem wordAtoms_stateWord {m n Δ : ℕ} {X : Type*} (P : Plan X (State (Fin m) (Fin n) Δ))
    (t : ℕ) (x : State (Fin m) (Fin n) Δ) :
    wordAtoms P t (stateWord x) = (P.step t x).atoms.map fun a => (a.1, stateWord a.2) := by
  have h : ∃ y : State (Fin m) (Fin n) Δ, stateWord y = stateWord x := ⟨x, rfl⟩
  rw [wordAtoms, dif_pos h, stateWord_injective h.choose_spec]

/-- The outcome words of `wordAtoms` are state words. -/
theorem wordAtoms_closed {m n Δ : ℕ} {X : Type*} (P : Plan X (State (Fin m) (Fin n) Δ))
    (t : ℕ) (w : List Bool) :
    ∀ a ∈ wordAtoms P t w, ∃ x : State (Fin m) (Fin n) Δ, stateWord x = a.2 := by
  intro a ha
  unfold wordAtoms at ha
  split_ifs at ha with h
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨b.2, rfl⟩
  · simp at ha

end Rows

section ProgramRows
open KMeansPhysicalCopies.RoundingTable

/-- **The table hypothesis of `SamplerRun` with the fixed state encoding.** For every grid family
and hard restriction `G`, with `P` the plan of the program on `G`:
1. the rows `ticketTableOf (wordAtoms P t w)` are the coded tables of the round laws at every
   state word, for every executed round `t` (the hypothesis
   `rowsOf G t (code G x) = codedTable (code G) (P.step t x)` of `SamplerRun`);
2. their outcome words are again state words (the invariant of `samplerRun_frame`);
3. state words have at most `stateWordBound Δ N` bits (the bound `B` of `samplerRun_frame`);
4. at state words, the atoms have the size `AtomsFit (programRowsOf Δ N) (programWidthOf Δ K N)
   (stateWordBound Δ N)` of the Lean 4.34.1 time bounds of the ticket machines.
Items 1 and 4 concern the executed rounds `t < rounds` only, since the clocks of later rounds are
classical choices without a size bound. A table machine for `SamplerRun` is therefore a
polynomial-time machine that writes the weight stream of the clamped atoms
`if t < rounds then wordAtoms P t w else [(1, w)]` from the grid word, the round and a state word
`w`, followed by the ticket machine (`samplerRun_frame_ticket` on Lean 4.34.1). -/
theorem program_rows_stateWord {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε)
    (grids : I.BudgetedGrids A.plan)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G) :
    letI : MetricSpace (Fin I.n) := I.space
    let U := (grids.build G hg).run
    let S := A.plan.schedule
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S (S.threshold A.plan.error)
    (∀ t < A.plan.schedule.rounds, ∀ x : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent),
      Ticket.ticketTableOf (wordAtoms P t (stateWord x)) = Sampler.codedTable stateWord (P.step t x)) ∧
    (∀ t w, ∀ a ∈ wordAtoms P t w,
      ∃ x : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent), stateWord x = a.2) ∧
    (∀ x : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent),
      (stateWord x).length ≤ stateWordBound (2^A.plan.exponent) I.encode.length) ∧
    (∀ t < A.plan.schedule.rounds, ∀ x : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent),
      Ticket.AtomsFit (Ticket.programRowsOf (2^A.plan.exponent) I.encode.length)
        (Ticket.programWidthOf (2^A.plan.exponent) (scheduleWidth A.plan.schedule)
          I.encode.length) (stateWordBound (2^A.plan.exponent) I.encode.length)
        (wordAtoms P t (stateWord x))) := by
  intro U S P
  refine ⟨Compose.rowsOf_ticketTable stateWord P.step A.plan.schedule.rounds (wordAtoms P)
      (fun t _ x => wordAtoms_stateWord P t x), wordAtoms_closed P,
    fun x => stateWord_le I A grids G x, fun t ht x => ?_⟩
  rw [wordAtoms_stateWord]
  exact (program_round_stateWord I A grids G hg t ht x).2.1

end ProgramRows


#print axioms stateWord_length
#print axioms state_ext
#print axioms stateWord_injective
#print axioms stateWordBound_mono
#print axioms stateWord_le
#print axioms program_round_stateWord
#print axioms wordAtoms_stateWord
#print axioms wordAtoms_closed
#print axioms program_rows_stateWord

end KMeansRuntime.StateWord
