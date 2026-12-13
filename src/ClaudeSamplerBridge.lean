import ClaudeSamplerSource
import OpenAITicketRank
import RandomTicketDraw
import RandomizedMeter
import RandomizedMetricKMeansTarget
import ClaudeParallelRoundingTable
import KRVerifiedKernel

/-!
# The fair-bit sampler machines answer as the project's sampler

Project Lean 4.20.1. `ClaudeSamplerSource` is compiled from the same source on this toolchain and
on OpenAI's pinned Lean 4.34.1, where `ClaudeSamplerMachine` proves:

* `blockRun_pack`: on `pairBits (tableWord rows, t)` the block machine returns
  `encodeOutcome (pick rows (fairValue t))`;
* `fallbackRun_pack`: on `pairBits (a, pairBits (tableWord rows, t))` the step machine returns
  `(pick rows (fairValue t)).getD a`;
* `retryRun_pack`: on `pairBits (tableWord rows, WordList.encode ts)` the retry machine returns
  `encodeOutcome (retryBlocks rows ts)`.

This file identifies `pick`, `fairValue` and `retryBlocks` with the project's sampler.

* `pick_ticketTable`: through `OpenAITicketRank.sampleBlock_eq_rank`, `pick (ticketTable l) v` is
  `sampleBlock l v`. With outcomes coded as words, `pick (codedTable code l) v` is
  `(sampleBlock l v).map code` (`pick_codedTable`).
* Bit order. `fairWord_tape`: on a tape row the project's `fairWord` reads the number
  `fairValue (tapeBlock row i n)` of the next `n` bits, first bit most significant. Hence one
  physical step `drawBlock` and its metered form `meteredBlock` are `pick` on the coded table with
  the fallback outcome (`drawBlock_coded`, `meteredBlock_tape`), and `drawTickets` reads its blocks
  consecutively and is `retryBlocks` (`drawTickets_tape`, `drawTickets_coded`), reading at most `t`
  blocks of bits (`drawTickets_tape_bits`).
* The law. `sum_fairValue`: the numbers of the `2^b` blocks of `b` bits are `0, ..., 2^b-1`, each
  once. So the existing theorems give the exact output law of the machines on uniform seeds:
  `block_law` (from `one_block_exact`) for one block, and `retry_law` (from `drawTickets_exact`) for
  `t` independent blocks.
* Paths. `samplePath_rows`: with states coded as words, the coded state of the project's
  `samplePath (meteredBlock tape a) s step n` is `pathWord` on the tape rows, which the path
  machine computes on Lean 4.34.1 (`pathRun_pack`). `row_law` and `path_law`: on uniform rows its
  law is exactly `samplePath` with `blockLaw`, so `bitPath_dominates` applies (`path_dominates`).
* Flat seeds. `samplePath_seed`: on the tape `seedTape W bits` of a flat seed the coded state is
  `pathWord` on the rows `chunkRows W n bits` (computed by `pathSeedRun`), and `path_law_seed`
  gives its law on a uniform flat seed of `M ≥ n * W` bits.
* Retries over paths. `drawPlan_paths` and `drawPlan_seed`: the coded outcome of the project's
  `drawPlan` with metered steps is the centers word of `retryPaths` on the attempts' rows, which
  the machine `retryPathRun` computes on Lean 4.34.1. `retry_paths_law_seed` and
  `drawPlan_law_seed`: on a uniform flat seed its law is exactly `drawPlan` with `blockLaw`
  (`drawPlan_law_option` for statistics of the optional centers word).
* Answers to a list of queries. `collect_law`: when the answer `f g` of every query on a uniform
  segment has the law of `draw g`, the collection `collectWith f` on independent uniform segments
  (computed on Lean 4.34.1 by `collectRun`, `collectRun_pack`) has the law of the project's
  `collectAnswers draw`. `collect_law_seed` cuts the segments from one uniform flat seed, and
  `drawExact_law_seed` gives the law of the project's `drawExact`: the collection over
  `queryList` followed by `finishTable`. `exactLaw_seed`: the law of the project's randomized
  algorithm `exactLaw`, through `sampleRestriction_is_drawPlan` for the hard restrictions.
* Only the executed rounds. `drawPlan_law_option_lt`: `drawPlan_law_option` with the table and
  block-length hypotheses only for the rounds `t < P.rounds` (`samplePath_congr`,
  `pathWord_congr`), so the project's per-round bound applies: `grids_block_bits`, for any grid
  family, bounds the block length of every executed round by `programBlockBits Δ K N`.
* The target. `seed_target_of`: with `3 ≤ K * A.success`, any grid family and a word-level
  sampler whose answers have the project's per-query laws, the output on a seed of `L` bits
  satisfies both conditions of `RandomizedMetricKMeansTarget` for the instance: every output is
  empty (timeout) or a good mask, and at least two thirds of the seeds give a nonempty output
  (from `exactLaw_seed`, `exact_sound`, `exact_timeout` and `KReplay.verified_kernel`).
  `seed_target_paths`: for each accuracy, `A`, `K` and a polynomial `coins = seedLengthP A K`
  (`seedLengthP_eval`) such that the same holds on seeds of `coins.eval N` bits whenever the
  hard queries are answered by the word function of the retry machine (`retryPaths` over the
  attempts of the query's segment) with tables, pass test and centers map correct on coded
  states, the other queries by `∅`, and `finishW` writes the mask of `finishTable`.
* The remaining machine statement. `SamplerRun A K` asks for one polynomial-time machine `run`
  with finite tape alphabets whose output on `frame I.encode ++ bits`, for every instance and
  every seed word of `seedLength A K N` bits, is the output word of `seed_target_paths` for some
  grid family and word functions satisfying its hypotheses. `target_of_samplerRun`: if for each
  accuracy some `A` and `K` with `3 ≤ K * A.success` satisfy `SamplerRun A K`, then
  `RandomizedMetricKMeansTarget` holds. `frameWord_eq`: the same-source `frameWord`, on which
  the machine `samplerRun` of `ClaudeSamplerMachine` reads its input (`samplerRun_frame`), is the
  project's `frame`.
-/

namespace KMeansRuntime.Sampler
open KMeansHistory
open scoped BigOperators

/-! ## Rank and the ticket table -/

theorem rank_eq_project (ws : List ℕ) (v : ℕ) : rank ws v = OpenAITicketRank.rank ws v := by
  induction ws generalizing v with
  | nil => rfl
  | cons w ws ih => simp only [rank, OpenAITicketRank.rank, ih]

/-- On the ticket table of a law, `pick` is the project's `sampleBlock`. -/
theorem pick_ticketTable {σ : Type*} (l : Law σ) (v : ℕ) : pick (ticketTable l) v = sampleBlock l v := by
  rw [OpenAITicketRank.sampleBlock_eq_rank, pick, rank_eq_project]

theorem pick_map {σ τ : Type*} (code : σ → τ) (rows : List (ℕ × σ)) (v : ℕ) :
    pick (rows.map (fun r => (r.1, code r.2))) v = (pick rows v).map code := by
  have hw : (rows.map (fun r => (r.1, code r.2))).map Prod.fst = rows.map Prod.fst := by
    rw [List.map_map]
    rfl
  unfold pick
  rw [hw]
  cases rank (rows.map Prod.fst) v with
  | none => rfl
  | some j =>
    show ((rows.map (fun r => (r.1, code r.2)))[j]?).map Prod.snd = ((rows[j]?).map Prod.snd).map code
    rw [List.getElem?_map]
    cases rows[j]? <;> rfl

/-- The ticket table of a law with its outcomes coded as words. -/
def codedTable {σ : Type*} (code : σ → List Bool) (l : Law σ) : List (ℕ × List Bool) :=
  (ticketTable l).map (fun r => (r.1, code r.2))

theorem pick_codedTable {σ : Type*} (code : σ → List Bool) (l : Law σ) (v : ℕ) :
    pick (codedTable code l) v = (sampleBlock l v).map code := by
  rw [codedTable, pick_map, pick_ticketTable]

theorem retryBlocks_map {σ τ : Type*} (code : σ → τ) (rows : List (ℕ × σ)) (ts : List (List Bool)) :
    retryBlocks (rows.map (fun r => (r.1, code r.2))) ts = (retryBlocks rows ts).map code := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [retryBlocks, pick_map]
    cases pick rows (fairValue t) with
    | none => exact ih
    | some o => rfl

/-! ## Fair bits on a tape -/

/-- The `n` bits of a tape row from position `i`, in reading order. -/
def tapeBlock (row : ℕ → Bool) : ℕ → ℕ → List Bool
  | _, 0 => []
  | i, n+1 => row i :: tapeBlock row (i+1) n

theorem tapeBlock_length (row : ℕ → Bool) (i n : ℕ) : (tapeBlock row i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [tapeBlock, ih]

theorem tapeBlock_eq_ofFn (row : ℕ → Bool) (i n : ℕ) :
    tapeBlock row i n = List.ofFn (fun k : Fin n => row (i + k)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [tapeBlock, ih, List.ofFn_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, List.cons.injEq, true_and]
    congr 1
    funext k
    rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- Port helper (Lean 4.34.1): core no longer has `Id.bind_eq` / `Id.pure_eq`; these are the same
equations (both `rfl`). -/
private theorem claude_id_bind_eq {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

private theorem claude_id_pure_eq {α : Type} (a : α) : (pure a : Id α) = a := rfl

/-- On a tape row, the project's `fairWord` reads the number of the next `n` bits, first bit
most significant, and advances the position by `n`. -/
theorem fairWord_tape (row : ℕ → Bool) (n i : ℕ) :
    (fairWord (tapeBitAt row) n).run i = (fairValue (tapeBlock row i n), i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hb : (tapeBitAt row ()).run i = (row i, i+1) := rfl
    simp only [fairWord, StateT.run_bind, hb, ih, claude_id_bind_eq, StateT.run_pure, claude_id_pure_eq]
    simp only [tapeBlock, fairValue, tapeBlock_length]
    exact Prod.ext rfl (by omega)

/-! ## One physical step -/

/-- One physical step on a tape row: the outcome picked by the number of the next block, or the
fallback outcome when that number is out of range. -/
theorem drawBlock_tape {σ : Type} (row : ℕ → Bool) (fallback : σ) (l : Law σ) (i : ℕ) :
    (drawBlock (tapeBitAt row) fallback l).run i =
      ((pick (ticketTable l) (fairValue (tapeBlock row i (Nat.log2 (ticketDen l)+1)))).getD fallback,
        i + (Nat.log2 (ticketDen l)+1)) := by
  simp only [drawBlock, StateT.run_bind, fairWord_tape, claude_id_bind_eq, StateT.run_pure, claude_id_pure_eq,
    pick_ticketTable]

/-- The metered step reads the whole `j`-th row of the tape. -/
theorem meteredBlock_tape {σ : Type} (tape : ℕ → ℕ → Bool) (fallback : σ) (l : Law σ) (j : ℕ) :
    (meteredBlock tape fallback l).run j =
      ((pick (ticketTable l) (fairValue (tapeBlock (tape j) 0 (Nat.log2 (ticketDen l)+1)))).getD fallback,
        j+1) := by
  show (Id.run ((drawBlock (tapeBitAt (tape j)) fallback l).run' 0), j+1) = _
  rw [StateT.run'_eq, drawBlock_tape]
  rfl

/-- With outcomes coded as words, one physical step is the fallback form of `pick` on the coded
table, which `fallbackRun` computes on Lean 4.34.1. -/
theorem drawBlock_coded {σ : Type} (code : σ → List Bool) (row : ℕ → Bool) (fallback : σ)
    (l : Law σ) (i : ℕ) :
    code ((drawBlock (tapeBitAt row) fallback l).run i).1 =
      (pick (codedTable code l) (fairValue (tapeBlock row i (Nat.log2 (ticketDen l)+1)))).getD
        (code fallback) := by
  rw [drawBlock_tape, pick_codedTable, ← pick_ticketTable]
  cases pick (ticketTable l) (fairValue (tapeBlock row i (Nat.log2 (ticketDen l)+1))) <;> rfl

/-! ## The block length read from the table -/

theorem bits_length_eq_log2 {n : ℕ} (hn : n ≠ 0) : n.bits.length = Nat.log2 n + 1 := by
  rw [Nat.size_eq_bits_len]
  apply le_antisymm
  · exact Nat.size_le.mpr ((Nat.log2_lt hn).mp (Nat.lt_succ_self _))
  · by_contra h
    have hs : n.size ≤ Nat.log2 n := by omega
    have hl := (Nat.log2_lt hn).mpr (Nat.size_le.mp hs)
    omega

/-- The binary length of the total weight of the coded ticket table is the project's block
length `Nat.log2 (ticketDen l) + 1`. -/
theorem codedTable_block_length {σ : Type*} (code : σ → List Bool) (l : Law σ) :
    ((codedTable code l).map Prod.fst).sum.bits.length = Nat.log2 (ticketDen l) + 1 := by
  have h : (codedTable code l).map Prod.fst = (ticketTable l).map Prod.fst := by
    rw [codedTable, List.map_map]
    rfl
  rw [h, ticketTable_total, bits_length_eq_log2 (ticketDen_pos l).ne']

theorem take_ofFn_row (row : ℕ → Bool) (b N : ℕ) (hN : b ≤ N) :
    (List.ofFn (fun k : Fin N => row k)).take b = tapeBlock row 0 b := by
  rw [tapeBlock_eq_ofFn]
  apply List.ext_getElem
  · simp [hN]
  · intro i h1 h2
    simp

/-- **One physical step read from a seed row.** On any prefix of at least `b` bits of the `j`-th
tape row, taking the first `b` bits, with `b` the binary length of the total ticket weight, and
selecting with the fallback gives the coded outcome of the project's metered step. On Lean 4.34.1,
`seedStep_pack` shows that the seed step machine returns exactly this word. -/
theorem meteredBlock_seed {σ : Type} (code : σ → List Bool) (tape : ℕ → ℕ → Bool) (fallback : σ)
    (l : Law σ) (j N : ℕ) (hN : Nat.log2 (ticketDen l) + 1 ≤ N) :
    code ((meteredBlock tape fallback l).run j).1 =
      (pick (codedTable code l) (fairValue ((List.ofFn (fun k : Fin N => tape j k)).take
        ((codedTable code l).map Prod.fst).sum.bits.length))).getD (code fallback) := by
  rw [codedTable_block_length, take_ofFn_row (tape j) _ N hN, meteredBlock_tape, pick_codedTable,
    ← pick_ticketTable]
  cases pick (ticketTable l) (fairValue (tapeBlock (tape j) 0 (Nat.log2 (ticketDen l) + 1))) <;> rfl

/-! ## Rejection with retries -/

/-- `t` consecutive blocks of `b` bits of a tape row from position `i`. -/
def tapeBlocks (row : ℕ → Bool) (b : ℕ) : ℕ → ℕ → List (List Bool)
  | _, 0 => []
  | i, t+1 => tapeBlock row i b :: tapeBlocks row b (i+b) t

/-- The project's `drawTickets` on a tape row reads consecutive blocks and returns the outcome of
the first block in range: it is `retryBlocks` on the ticket table. -/
theorem drawTickets_tape {σ : Type} (row : ℕ → Bool) (l : Law σ) (t i : ℕ) :
    ((drawTickets (tapeBitAt row) l t).run i).1 =
      retryBlocks (ticketTable l) (tapeBlocks row (Nat.log2 (ticketDen l)+1) i t) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [drawTickets, StateT.run_bind, fairWord_tape, claude_id_bind_eq, tapeBlocks, retryBlocks,
      pick_ticketTable]
    cases sampleBlock l (fairValue (tapeBlock row i (Nat.log2 (ticketDen l)+1))) with
    | none => exact ih _
    | some x => rfl

/-- With outcomes coded as words, `drawTickets` on a tape row is `retryBlocks` on the coded table,
which `retryRun` computes on Lean 4.34.1. -/
theorem drawTickets_coded {σ : Type} (code : σ → List Bool) (row : ℕ → Bool) (l : Law σ) (t i : ℕ) :
    (((drawTickets (tapeBitAt row) l t).run i).1).map code =
      retryBlocks (codedTable code l) (tapeBlocks row (Nat.log2 (ticketDen l)+1) i t) := by
  rw [drawTickets_tape, codedTable, retryBlocks_map]

/-- The fair bits `drawTickets` reads on a tape row: at most `t` blocks of
`Nat.log2 (ticketDen l) + 1` bits, the blocks `tapeBlocks` that `retryBlocks` is given. -/
theorem drawTickets_tape_bits {σ : Type} (row : ℕ → Bool) (l : Law σ) (t i : ℕ) :
    ((drawTickets (tapeBitAt row) l t).run i).2 ≤ i + t * (Nat.log2 (ticketDen l)+1) := by
  induction t generalizing i with
  | zero =>
    show i ≤ i + 0 * (Nat.log2 (ticketDen l)+1)
    omega
  | succ t ih =>
    have e : (t+1) * (Nat.log2 (ticketDen l)+1) =
        t * (Nat.log2 (ticketDen l)+1) + (Nat.log2 (ticketDen l)+1) := by ring
    simp only [drawTickets, StateT.run_bind, fairWord_tape, claude_id_bind_eq]
    cases sampleBlock l (fairValue (tapeBlock row i (Nat.log2 (ticketDen l)+1))) with
    | none =>
      have h := ih (i + (Nat.log2 (ticketDen l)+1))
      show ((drawTickets (tapeBitAt row) l t).run (i + (Nat.log2 (ticketDen l)+1))).2 ≤ _
      omega
    | some x =>
      show i + (Nat.log2 (ticketDen l)+1) ≤ i + (t+1) * (Nat.log2 (ticketDen l)+1)
      omega

/-! ## The exact law on uniform seeds -/

/-- The numbers of the blocks of `b` bits are `0, ..., 2^b - 1`, each once. -/
theorem sum_fairValue (b : ℕ) (g : ℕ → ℝ) :
    ∑ s : Fin b → Bool, g (fairValue (List.ofFn s)) = ∑ i ∈ Finset.range (2^b), g i := by
  induction b generalizing g with
  | zero => simp [fairValue]
  | succ b ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (b+1) => Bool))
      (fun s => g (fairValue (List.ofFn s))), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, fairValue,
      List.length_ofFn]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [ih g, ih (fun i => g (2^b + i)), pow_succ, Nat.mul_two, Finset.sum_range_add]
    ring

/-- **One block.** For every statistic vanishing on `none`, the average over all seeds of `b`
fair bits of `pick` on the ticket table equals `ticketFraction l` times its expectation under `l`. -/
theorem block_law {σ : Type} (l : Law σ) (f : Option σ → ℝ) (zero : f none = 0) :
    (∑ s : Fin (Nat.log2 (ticketDen l)+1) → Bool, f (pick (ticketTable l) (fairValue (List.ofFn s)))) /
        (2:ℝ)^(Nat.log2 (ticketDen l)+1) =
      ticketFraction l * expect l (fun x => f (some x)) := by
  simp only [pick_ticketTable]
  rw [sum_fairValue (Nat.log2 (ticketDen l)+1) (fun i => f (sampleBlock l i)), ← fairWord_mean]
  exact one_block_exact l f zero

/-- The blocks of a seed of `t` blocks of `b` bits. -/
def seedBlocks {t b : ℕ} (s : Fin t → Fin b → Bool) : List (List Bool) :=
  List.ofFn (fun a => List.ofFn (s a))

/-- Splitting off the first block of a seed: it selects a row, or passes to the other blocks. -/
theorem sum_seed_split {σ : Type} (rows : List (ℕ × σ)) (b t : ℕ) (F : Option σ → ℝ) :
    (∑ s : Fin (t+1) → Fin b → Bool, F (retryBlocks rows (seedBlocks s))) =
      ∑ i ∈ Finset.range (2^b), (pick rows i).elim
        (∑ s : Fin t → Fin b → Bool, F (retryBlocks rows (seedBlocks s)))
        (fun x => ((2:ℝ)^b)^t * F (some x)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Fin b → Bool))
    (fun s => F (retryBlocks rows (seedBlocks s))), Fintype.sum_prod_type]
  rw [← sum_fairValue b (fun i => (pick rows i).elim
      (∑ s : Fin t → Fin b → Bool, F (retryBlocks rows (seedBlocks s)))
      (fun x => ((2:ℝ)^b)^t * F (some x)))]
  apply Finset.sum_congr rfl
  intro s0 _
  simp only [Fin.consEquiv_apply, seedBlocks, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    retryBlocks]
  cases pick rows (fairValue (List.ofFn s0)) with
  | none => rfl
  | some x =>
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Retries.** For every statistic, the average over all seeds of `t` independent blocks of
`retryBlocks` on the ticket table is its expectation under the project's `ticketDrawLaw l t`. -/
theorem retry_law {σ : Type} (l : Law σ) (f : Option σ → ℝ) (t : ℕ) :
    (∑ s : Fin t → Fin (Nat.log2 (ticketDen l)+1) → Bool,
        f (retryBlocks (ticketTable l) (seedBlocks s))) /
        ((2:ℝ)^(Nat.log2 (ticketDen l)+1))^t =
      expect (ticketDrawLaw l t) f := by
  induction t with
  | zero =>
    simp [seedBlocks, retryBlocks, ticketDrawLaw, drawTickets, lawMonad, exp_start]
    exact (exp_start _ _).symm
  | succ t ih =>
    change _ = expect (bind (wordLaw (Nat.log2 (ticketDen l)+1)) (fun i => match sampleBlock l i with
      | none => ticketDrawLaw l t | some x => start (some x))) f
    rw [tower, fairWord_mean, sum_seed_split, pow_succ ((2:ℝ)^(Nat.log2 (ticketDen l)+1)) t,
      ← div_div]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [pick_ticketTable]
    cases sampleBlock l i with
    | none => exact ih
    | some x =>
      show ((2:ℝ)^(Nat.log2 (ticketDen l)+1))^t * f (some x) / ((2:ℝ)^(Nat.log2 (ticketDen l)+1))^t =
        expect (start (some x)) f
      rw [exp_start]
      field_simp

/-! ## The output laws of the machines -/

/-- **Output law of one block.** With outcomes coded as words, the average over all seeds of `b`
fair bits of any statistic `F` of the encoded outcome, with `F [] = 0`, is `ticketFraction l`
times the expectation of `F (true :: code x)` under `l`. On Lean 4.34.1, `blockRun_pack` shows
that this encoded outcome is the output of the block machine on the coded ticket-table word. -/
theorem block_law_coded {σ : Type} (code : σ → List Bool) (l : Law σ) (F : List Bool → ℝ)
    (zero : F [] = 0) :
    (∑ s : Fin (Nat.log2 (ticketDen l)+1) → Bool,
        F (encodeOutcome (pick (codedTable code l) (fairValue (List.ofFn s))))) /
        (2:ℝ)^(Nat.log2 (ticketDen l)+1) =
      ticketFraction l * expect l (fun x => F (true :: code x)) := by
  have h := block_law l (fun o => F (encodeOutcome (o.map code))) zero
  simp only [pick_ticketTable, ← pick_codedTable] at h
  exact h

/-- **Output law of the retries.** With outcomes coded as words, the average over all seeds of `t`
independent blocks of any statistic of the encoded outcome is its expectation under the project's
`ticketDrawLaw l t`. On Lean 4.34.1, `retryRun_pack` shows that this encoded outcome is the output
of the retry machine on the coded ticket-table word and the blocks. -/
theorem retry_law_coded {σ : Type} (code : σ → List Bool) (l : Law σ) (F : List Bool → ℝ) (t : ℕ) :
    (∑ s : Fin t → Fin (Nat.log2 (ticketDen l)+1) → Bool,
        F (encodeOutcome (retryBlocks (codedTable code l) (seedBlocks s)))) /
        ((2:ℝ)^(Nat.log2 (ticketDen l)+1))^t =
      expect (ticketDrawLaw l t) (fun o => F (encodeOutcome (o.map code))) := by
  have h := retry_law l (fun o => F (encodeOutcome (o.map code))) t
  simp only [← retryBlocks_map] at h
  exact h

/-- With `drawTickets_exact`: after `t` blocks the encoded outcome has the target law scaled by
`1 - (1 - ticketFraction l)^t`; the remaining mass is the timeout `[]`. -/
theorem retry_law_exact {σ : Type} (code : σ → List Bool) (l : Law σ) (F : List Bool → ℝ)
    (zero : F [] = 0) (t : ℕ) :
    (∑ s : Fin t → Fin (Nat.log2 (ticketDen l)+1) → Bool,
        F (encodeOutcome (retryBlocks (codedTable code l) (seedBlocks s)))) /
        ((2:ℝ)^(Nat.log2 (ticketDen l)+1))^t =
      (1 - (1 - ticketFraction l)^t) * expect l (fun x => F (true :: code x)) := by
  rw [retry_law_coded]
  exact drawTickets_exact l (fun o => F (encodeOutcome (o.map code))) zero t

/-! ## Paths: one physical step per tape row

`samplePath (meteredBlock tape a) s step n` reads the tape rows `j, j+1, ..., j+n-1`, one per
round. On Lean 4.34.1, `pathRun_pack` shows that the path machine returns `pathWord rowsOf a w rs`
on the word list of the rows `rs`, for any table machine that returns the ticket-table word
`tableWord (rowsOf t w)` of round `t` at state word `w`. Here the coded tables of the rounds are
`rowsOf t (code x) = codedTable code (step t x)`: `samplePath_rows` identifies the path with
`pathWord` on the tape rows read on their first `W` bits, for any `W` at least the block length of
every round, and `path_law` gives the exact law of `pathWord` on uniform rows, the project's
`samplePath` with `blockLaw`, to which `bitPath_dominates` applies (`path_dominates`). -/

theorem bits_length_eq_bitLength (n : ℕ) : n.bits.length = bitLength n := by
  by_cases h : n = 0
  · subst h
    simp [bitLength]
  · simp only [bitLength, h, ↓reduceIte]
    exact bits_length_eq_log2 h

/-- One physical step on a tape row, with outcomes coded as words, is `rowStep` on the coded
table: the first `Nat.log2 (ticketDen l) + 1` bits of the row select the outcome. -/
theorem rowStep_coded {σ : Type} (code : σ → List Bool) (a : σ) (l : Law σ) (row : List Bool) :
    rowStep (code a) (codedTable code l) row =
      code ((sampleBlock l (fairValue (row.take (Nat.log2 (ticketDen l) + 1)))).getD a) := by
  rw [rowStep, ← bits_length_eq_bitLength, codedTable_block_length, pick_codedTable]
  cases sampleBlock l (fairValue (row.take (Nat.log2 (ticketDen l) + 1))) <;> rfl

/-- The `n` tape rows from row `j`, each read on its first `W` bits. -/
def tapeRows (tape : ℕ → ℕ → Bool) (W j n : ℕ) : List (List Bool) :=
  List.ofFn (fun t : Fin n => List.ofFn (fun k : Fin W => tape (j + t) k))

theorem tapeRows_length (tape : ℕ → ℕ → Bool) (W j n : ℕ) : (tapeRows tape W j n).length = n := by
  simp [tapeRows]

theorem tapeRows_succ (tape : ℕ → ℕ → Bool) (W j n : ℕ) :
    tapeRows tape W j (n+1) = tapeRows tape W j n ++ [List.ofFn (fun k : Fin W => tape (j + n) k)] := by
  rw [tapeRows, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- **Paths of the metered sampler.** With states coded as words and the coded ticket table of
round `t` at state `x` given by `rowsOf t (code x)`, the coded state after `n` metered steps from
tape row `j` is `pathWord` on the tape rows `j, ..., j+n-1`, read on their first `W` bits, for any
`W` at least the block length `Nat.log2 (ticketDen (step t x)) + 1` of every round. On Lean 4.34.1,
`pathRun_pack` shows that the path machine returns this word. -/
theorem samplePath_rows {σ : Type} (code : σ → List Bool) (tape : ℕ → ℕ → Bool) (a s : σ)
    (step : ℕ → σ → Law σ) (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (step t x)) + 1 ≤ W) (n j : ℕ) :
    code ((samplePath (meteredBlock tape a) s step n).run j).1 =
      pathWord rowsOf (code a) (code s) (tapeRows tape W j n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tapeRows_succ, pathWord_concat, tapeRows_length, ← ih, hrows]
    show code ((meteredBlock tape a (step n ((samplePath (meteredBlock tape a) s step n).run j).1)).run
      ((samplePath (meteredBlock tape a) s step n).run j).2).1 = _
    rw [path_blocks, meteredBlock_seed code tape a _ (j + n) W (hW n _), bits_length_eq_bitLength]
    rfl

/-- A row of `W` fair bits read on its first `b ≤ W` bits: every block of `b` bits occurs
`2^(W-b)` times. -/
theorem sum_take (W : ℕ) : ∀ (b : ℕ) (h : List Bool → ℝ), b ≤ W →
    ∑ r : Fin W → Bool, h ((List.ofFn r).take b) =
      (2:ℝ)^(W-b) * ∑ r : Fin b → Bool, h (List.ofFn r) := by
  induction W with
  | zero =>
    intro b h hb
    obtain rfl : b = 0 := by omega
    simp
  | succ W ih =>
    intro b h hb
    cases b with
    | zero =>
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    | succ b =>
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (W+1) => Bool))
          (fun r => h ((List.ofFn r).take (b+1))), Fintype.sum_prod_type, Fintype.sum_bool,
        ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (b+1) => Bool)) (fun r => h (List.ofFn r)),
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        List.take_succ_cons]
      rw [ih b (fun l => h (true :: l)) (by omega), ih b (fun l => h (false :: l)) (by omega),
        show W + 1 - (b + 1) = W - b by omega]
      ring

/-- **One physical step on a uniform row.** On a row of `W` fair bits, `W` at least the block
length, the coded outcome of `rowStep` has the law of the project's `blockLaw a l`. -/
theorem row_law {σ : Type} (code : σ → List Bool) (a : σ) (l : Law σ) (W : ℕ)
    (hW : Nat.log2 (ticketDen l) + 1 ≤ W) (F : List Bool → ℝ) :
    (∑ r : Fin W → Bool, F (rowStep (code a) (codedTable code l) (List.ofFn r))) / (2:ℝ)^W =
      expect (blockLaw a l) (fun x => F (code x)) := by
  simp only [rowStep_coded]
  have h1 := sum_take W (Nat.log2 (ticketDen l) + 1)
    (fun t => F (code ((sampleBlock l (fairValue t)).getD a))) hW
  have h2 := sum_fairValue (Nat.log2 (ticketDen l) + 1)
    (fun i => F (code ((sampleBlock l i).getD a)))
  beta_reduce at h1 h2
  rw [h1, h2, blockLaw, tower]
  simp only [exp_start]
  rw [fairWord_mean]
  have e : (2:ℝ)^W = 2^(W - (Nat.log2 (ticketDen l) + 1)) * 2^(Nat.log2 (ticketDen l) + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hW]
  rw [e, mul_div_mul_left _ _ (by positivity)]

theorem seedBlocks_snoc {n W : ℕ} (last : Fin W → Bool) (init : Fin n → Fin W → Bool) :
    seedBlocks ((Fin.snocEquiv (fun _ : Fin (n+1) => Fin W → Bool)) (last, init)) =
      seedBlocks init ++ [List.ofFn last] := by
  rw [seedBlocks, List.ofFn_succ', List.concat_eq_append]
  simp [seedBlocks, Fin.snocEquiv]

theorem seedBlocks_length {n W : ℕ} (r : Fin n → Fin W → Bool) : (seedBlocks r).length = n := by
  simp [seedBlocks]

/-- **Law of a path on uniform rows.** On `n` independent rows of `W` fair bits, `W` at least the
block length of every round, the coded state `pathWord` after one physical step per row has the
law of the project's `samplePath` with `blockLaw`: the average of every statistic `F` of the word
is its expectation under that law. -/
theorem path_law {σ : Type} (code : σ → List Bool) (a s : σ) (step : ℕ → σ → Law σ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (step t x)) + 1 ≤ W) (n : ℕ) (F : List Bool → ℝ) :
    (∑ r : Fin n → Fin W → Bool, F (pathWord rowsOf (code a) (code s) (seedBlocks r))) /
        ((2:ℝ)^W)^n =
      expect (@samplePath Law lawMonad σ (blockLaw a) s step n) (fun x => F (code x)) := by
  induction n generalizing F with
  | zero =>
    simp [seedBlocks, pathWord_nil, samplePath, lawMonad, exp_start]
    exact (exp_start _ _).symm
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Fin W → Bool))
      (fun r => F (pathWord rowsOf (code a) (code s) (seedBlocks r))), Fintype.sum_prod_type]
    simp only [seedBlocks_snoc, pathWord_concat, seedBlocks_length]
    rw [Finset.sum_comm, pow_succ, ← div_div]
    have hih := ih (fun w => ∑ last : Fin W → Bool, F (rowStep (code a) (rowsOf n w) (List.ofFn last)))
    beta_reduce at hih
    rw [hih]
    change _ = expect (bind (@samplePath Law lawMonad σ (blockLaw a) s step n)
      (fun x => blockLaw a (step n x))) (fun x => F (code x))
    rw [tower, div_eq_mul_inv, mul_comm, ← exp_mul]
    congr 1
    funext x
    rw [hrows, ← row_law code a (step n x) W (hW n x) F, div_eq_mul_inv, mul_comm]

/-- With `bitPath_dominates`: for every nonnegative statistic of the coded state, the average over
`n` uniform rows of `W` bits of `pathWord` keeps at least `2^-n` of its expectation under the ideal
transitions `run s step n`. -/
theorem path_dominates {σ : Type} (code : σ → List Bool) (a s : σ) (step : ℕ → σ → Law σ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (step t x)) + 1 ≤ W) (n : ℕ) (F : List Bool → ℝ)
    (nn : ∀ w, 0 ≤ F w) :
    (1/2:ℝ)^n * expect (run s step n) (fun x => F (code x)) ≤
      (∑ r : Fin n → Fin W → Bool, F (pathWord rowsOf (code a) (code s) (seedBlocks r))) /
        ((2:ℝ)^W)^n := by
  rw [path_law code a s step rowsOf hrows W hW n F]
  exact bitPath_dominates a s step n (fun x => F (code x)) (fun x => nn (code x))

#print axioms samplePath_rows
#print axioms row_law
#print axioms path_law
#print axioms path_dominates

/-! ## Paths from a flat seed

The seed of a machine is one flat word. Cut into rows of `W` bits (`chunkRows`, computed on
Lean 4.34.1 by `seedRows`), it is the tape `seedTape W bits` of the project's metered sampler
(`samplePath_seed`), and a uniform seed of `M ≥ n * W` bits gives `n` independent uniform rows
(`path_law_seed`). -/

/-- The tape of a flat seed cut into rows of `W` bits: bit `k` of row `i` is bit `W * i + k` of
the seed, and `false` beyond its end. -/
def seedTape (W : ℕ) (bits : List Bool) : ℕ → ℕ → Bool := fun i k => bits.getD (W * i + k) false

theorem chunkRows_eq_tapeRows (W n : ℕ) (bits : List Bool) (hn : W * n ≤ bits.length) :
    chunkRows W n bits = tapeRows (seedTape W bits) W 0 n := by
  unfold chunkRows tapeRows
  apply congrArg List.ofFn
  funext i
  have hi : W * i.val + W ≤ bits.length := by
    have h2 : W * (i.val + 1) ≤ W * n := Nat.mul_le_mul_left W i.isLt
    rw [Nat.mul_succ] at h2
    omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro k h1 h2
    have hk : k < W := by simpa using h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, seedTape, Nat.zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show W * i.val + k < bits.length by omega),
      Option.getD_some]

/-- **Paths from a flat seed.** On the tape of a flat seed of at least `n * W` bits, the coded
state after `n` metered steps is `pathWord` on the `n` rows of `W` bits of the seed. On Lean
4.34.1, `pathSeedRun_pack` shows that the machine returns this word on the seed. -/
theorem samplePath_seed {σ : Type} (code : σ → List Bool) (a s : σ) (step : ℕ → σ → Law σ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (step t x)) + 1 ≤ W) (n : ℕ) (bits : List Bool)
    (hn : W * n ≤ bits.length) :
    code ((samplePath (meteredBlock (seedTape W bits) a) s step n).run 0).1 =
      pathWord rowsOf (code a) (code s) (chunkRows W n bits) := by
  rw [chunkRows_eq_tapeRows W n bits hn]
  exact samplePath_rows code (seedTape W bits) a s step rowsOf hrows W hW n 0

theorem chunkRows_take (W n : ℕ) (bits : List Bool) :
    chunkRows W n (bits.take (n * W)) = chunkRows W n bits := by
  unfold chunkRows
  apply congrArg List.ofFn
  funext i
  have hi : W * i.val + W ≤ n * W := by
    have h2 : W * (i.val + 1) ≤ W * n := Nat.mul_le_mul_left W i.isLt
    rw [Nat.mul_succ, Nat.mul_comm W n] at h2
    omega
  rw [List.drop_take, List.take_take]
  congr 1
  omega

theorem chunkRows_ofFn (W n : ℕ) (s : Fin (n * W) → Bool) :
    chunkRows W n (List.ofFn s) =
      seedBlocks (fun (i : Fin n) (j : Fin W) => s (finProdFinEquiv (i, j))) := by
  unfold chunkRows seedBlocks
  apply congrArg List.ofFn
  funext i
  have hi : W * i.val + W ≤ n * W := by
    have h2 : W * (i.val + 1) ≤ W * n := Nat.mul_le_mul_left W i.isLt
    rw [Nat.mul_succ, Nat.mul_comm W n] at h2
    omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro k h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]
    omega

/-- Cutting a flat seed of `n * W` bits into rows is a bijection onto the seeds of `n` rows. -/
theorem sum_flat (n W : ℕ) (G : (Fin n → Fin W → Bool) → ℝ) :
    ∑ s : Fin (n * W) → Bool, G (fun i j => s (finProdFinEquiv (i, j))) =
      ∑ r : Fin n → Fin W → Bool, G r :=
  Equiv.sum_comp ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry (Fin n) (Fin W) Bool)) G

/-- **Law of a path from a uniform flat seed.** On a uniform seed of `M ≥ n * W` bits, the coded
state `pathWord` after one physical step per row of `W` bits has the law of the project's
`samplePath` with `blockLaw`, `W` at least the block length of every round. -/
theorem path_law_seed {σ : Type} (code : σ → List Bool) (a s : σ) (step : ℕ → σ → Law σ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (step t x)) + 1 ≤ W) (n M : ℕ) (hM : n * W ≤ M)
    (F : List Bool → ℝ) :
    (∑ r : Fin M → Bool, F (pathWord rowsOf (code a) (code s) (chunkRows W n (List.ofFn r)))) /
        (2:ℝ)^M =
      expect (@samplePath Law lawMonad σ (blockLaw a) s step n) (fun x => F (code x)) := by
  have h1 := sum_take M (n * W) (fun l => F (pathWord rowsOf (code a) (code s) (chunkRows W n l))) hM
  beta_reduce at h1
  simp only [chunkRows_take] at h1
  rw [h1]
  simp only [chunkRows_ofFn]
  rw [sum_flat n W (fun r => F (pathWord rowsOf (code a) (code s) (seedBlocks r))),
    ← path_law code a s step rowsOf hrows W hW n F]
  have e : (2:ℝ)^M = 2^(M - n * W) * ((2:ℝ)^W)^n := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm W n, Nat.sub_add_cancel hM]
  rw [e, mul_div_mul_left _ _ (by positivity)]

#print axioms samplePath_seed
#print axioms path_law_seed

/-! ## Rejection with retries over paths

The project's `drawPlan` retries whole paths with `retryWith`: attempt `i` runs `R` metered steps
on its own tape rows, and the first attempt whose final state passes `trialPass` gives the outcome,
mapped to its centers. `retryWith_paths` and `drawPlan_paths` identify it with `retryPaths` on the
attempts' tape rows, which the machine `retryPathRun` computes on Lean 4.34.1
(`retryPathRun_pack`); `drawPlan_seed` does so on the tape of a flat seed. `retry_paths_law` and
`retry_paths_law_seed` give the exact law on uniform seeds: the project's `retryWith` over
`samplePath` with `blockLaw`, so `drawPlan_law_seed` is the law of `drawPlan` with `blockLaw`. -/

/-- The attempts of `retryWith` over metered paths on a tape: attempt `i` reads the tape rows
`j + R * i, ..., j + R * i + R - 1`. -/
theorem retryWith_paths {σ : Type} (code : σ → List Bool) (tape : ℕ → ℕ → Bool) (a s : σ)
    (step : ℕ → σ → Law σ) (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (step t x)) + 1 ≤ W) (R : ℕ)
    (pass : σ → Bool) (passW : List Bool → Bool) (hpass : ∀ x, passW (code x) = pass x) :
    ∀ (fuel j : ℕ),
      (((retryWith (fun _ => samplePath (meteredBlock tape a) s step R) pass fuel).run j).1).map code =
        retryPaths rowsOf (code a) (code s) passW
          (List.ofFn (fun i : Fin fuel => tapeRows tape W (j + R * i) R))
  | 0, _ => rfl
  | fuel+1, j => by
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    have hx := samplePath_rows code tape a s step rowsOf hrows W hW R j
    have hj := path_blocks tape a s step R j
    show ((if pass ((samplePath (meteredBlock tape a) s step R).run j).1 then
        (pure (some ((samplePath (meteredBlock tape a) s step R).run j).1) : StateM ℕ (Option σ))
      else retryWith (fun _ => samplePath (meteredBlock tape a) s step R) pass fuel).run
        ((samplePath (meteredBlock tape a) s step R).run j).2).1.map code = _
    simp only [retryPaths]
    rw [← hx, hpass, hj]
    cases pass ((samplePath (meteredBlock tape a) s step R).run j).1 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [retryWith_paths code tape a s step rowsOf hrows W hW R pass passW hpass fuel (j + R)]
      congr 1
      congr 1
      funext i
      congr 1
      ring

/-- **The plan sampler on a tape.** With coded states, coded tables, a word test `passW` for
`trialPass` and a word map `centersOf` for the centers, the coded outcome of the project's
`drawPlan` with metered steps is the centers word of `retryPaths` on the attempts' tape rows. -/
theorem drawPlan_paths {X σ : Type} [DecidableEq X] (code : σ → List Bool)
    (codeF : Finset X → List Bool) (tape : ℕ → ℕ → Bool) (a : σ) (P : Plan X σ)
    (d : X → X → ℚ) (C G : Finset X) (k c fuel : ℕ) (β L : ℚ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (P.step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (P.step t x)) + 1 ≤ W)
    (passW : List Bool → Bool) (hpass : ∀ x, passW (code x) = trialPass P d C G k c β L x)
    (centersOf : List Bool → List Bool) (hcent : ∀ x, centersOf (code x) = codeF (P.centers x))
    (j : ℕ) :
    (((drawPlan (meteredBlock tape a) P d C G k c fuel β L).run j).1).map codeF =
      (retryPaths rowsOf (code a) (code P.startState) passW
        (List.ofFn (fun i : Fin fuel => tapeRows tape W (j + P.rounds * i) P.rounds))).map
        centersOf := by
  rw [← retryWith_paths code tape a P.startState P.step rowsOf hrows W hW P.rounds _ passW hpass
    fuel j]
  show (((retryWith (fun _ => samplePath (meteredBlock tape a) P.startState P.step P.rounds)
    (trialPass P d C G k c β L) fuel).run j).1.map P.centers).map codeF = _
  rw [Option.map_map, Option.map_map]
  congr 1
  funext x
  exact (hcent x).symm

theorem attemptRows_eq_tapeRows (W R fuel : ℕ) (bits : List Bool)
    (hb : fuel * (R * W) ≤ bits.length) :
    attemptRows W R fuel bits =
      List.ofFn (fun i : Fin fuel => tapeRows (seedTape W bits) W (0 + R * i) R) := by
  unfold attemptRows chunkRows
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have hi : R * W * i.val + R * W ≤ bits.length := by
    have h2 : (i.val + 1) * (R * W) ≤ fuel * (R * W) := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at h2
    have h3 : R * W * i.val = i.val * (R * W) := Nat.mul_comm _ _
    omega
  show List.ofFn (fun k : Fin R => ((((bits.drop (R * W * i.val)).take (R * W)).drop (W * k.val)).take W)) = _
  unfold tapeRows
  apply congrArg List.ofFn
  funext k
  have hk : W * k.val + W ≤ R * W := by
    have h2 : (k.val + 1) * W ≤ R * W := Nat.mul_le_mul_right _ k.isLt
    rw [Nat.succ_mul] at h2
    have h3 : W * k.val = k.val * W := Nat.mul_comm _ _
    omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro m h1 h2
    have hm : m < W := by simpa using h2
    have hidx : W * (0 + R * i.val + k.val) + m = R * W * i.val + (W * k.val + m) := by ring
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, seedTape, hidx,
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show R * W * i.val + (W * k.val + m) < bits.length by omega),
      Option.getD_some]

/-- **The plan sampler on a flat seed.** On the tape of a flat seed of at least
`fuel * (R * W)` bits, `R` the number of rounds, the coded outcome of the project's `drawPlan` with
metered steps is the centers word of `retryPaths` on the attempts `attemptRows` of the seed, which
the machine `retryPathRun` computes on Lean 4.34.1 (`retryPathRun_pack`). -/
theorem drawPlan_seed {X σ : Type} [DecidableEq X] (code : σ → List Bool)
    (codeF : Finset X → List Bool) (a : σ) (P : Plan X σ)
    (d : X → X → ℚ) (C G : Finset X) (k c fuel : ℕ) (β L : ℚ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (P.step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (P.step t x)) + 1 ≤ W)
    (passW : List Bool → Bool) (hpass : ∀ x, passW (code x) = trialPass P d C G k c β L x)
    (centersOf : List Bool → List Bool) (hcent : ∀ x, centersOf (code x) = codeF (P.centers x))
    (bits : List Bool) (hb : fuel * (P.rounds * W) ≤ bits.length) :
    (((drawPlan (meteredBlock (seedTape W bits) a) P d C G k c fuel β L).run 0).1).map codeF =
      (retryPaths rowsOf (code a) (code P.startState) passW
        (attemptRows W P.rounds fuel bits)).map centersOf := by
  rw [drawPlan_paths code codeF (seedTape W bits) a P d C G k c fuel β L rowsOf hrows W hW passW
    hpass centersOf hcent 0, attemptRows_eq_tapeRows W P.rounds fuel bits hb]

/-- **Law of the retries over paths.** On `fuel` independent attempts of `R` uniform rows of `W`
bits, `W` at least the block length of every round, every statistic of the outcome of
`retryPaths` averages to its expectation under the project's `retryWith` over `samplePath` with
`blockLaw`. -/
theorem retry_paths_law {σ : Type} (code : σ → List Bool) (a s : σ) (step : ℕ → σ → Law σ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (step t x)) + 1 ≤ W) (R : ℕ)
    (pass : σ → Bool) (passW : List Bool → Bool) (hpass : ∀ x, passW (code x) = pass x)
    (G : Option (List Bool) → ℝ) (fuel : ℕ) :
    (∑ r : Fin fuel → Fin R → Fin W → Bool,
        G (retryPaths rowsOf (code a) (code s) passW (List.ofFn (fun i => seedBlocks (r i))))) /
        (((2:ℝ)^W)^R)^fuel =
      expect (@retryWith Law lawMonad σ (fun _ => @samplePath Law lawMonad σ (blockLaw a) s step R)
        pass fuel) (fun o => G (o.map code)) := by
  induction fuel with
  | zero =>
    simp [retryPaths, retryWith, lawMonad, exp_start]
    exact (exp_start _ _).symm
  | succ fuel ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (fuel+1) => Fin R → Fin W → Bool))
      (fun r => G (retryPaths rowsOf (code a) (code s) passW (List.ofFn (fun i => seedBlocks (r i))))),
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, retryPaths]
    set S := ∑ r : Fin fuel → Fin R → Fin W → Bool,
      G (retryPaths rowsOf (code a) (code s) passW (List.ofFn (fun i => seedBlocks (r i)))) with hS
    set N : ℝ := (((2:ℝ)^W)^R)^fuel with hN
    have hNpos : 0 < N := by positivity
    have hcard : (Fintype.card (Fin fuel → Fin R → Fin W → Bool) : ℝ) = N := by
      simp [hN, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hsplit : ∀ r0 : Fin R → Fin W → Bool,
        (∑ rest : Fin fuel → Fin R → Fin W → Bool,
          G (if passW (pathWord rowsOf (code a) (code s) (seedBlocks r0)) = true then
              some (pathWord rowsOf (code a) (code s) (seedBlocks r0))
            else retryPaths rowsOf (code a) (code s) passW (List.ofFn (fun i => seedBlocks (rest i))))) =
        N * (if passW (pathWord rowsOf (code a) (code s) (seedBlocks r0)) = true then
            G (some (pathWord rowsOf (code a) (code s) (seedBlocks r0))) else S / N) := by
      intro r0
      by_cases h : passW (pathWord rowsOf (code a) (code s) (seedBlocks r0)) = true
      · simp only [h, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        field_simp
        exact hS.symm
    rw [Finset.sum_congr rfl (fun r0 _ => hsplit r0), ← Finset.mul_sum, pow_succ,
      mul_div_mul_left _ _ hNpos.ne']
    have hp := path_law code a s step rowsOf hrows W hW R
      (fun w => if passW w = true then G (some w) else S / N)
    beta_reduce at hp
    rw [hp, ih]
    change _ = expect (bind (@samplePath Law lawMonad σ (blockLaw a) s step R)
      (fun x => if pass x then start (some x) else
        @retryWith Law lawMonad σ (fun _ => @samplePath Law lawMonad σ (blockLaw a) s step R) pass fuel))
      (fun o => G (o.map code))
    rw [tower]
    congr 1
    funext x
    rw [hpass]
    cases pass x <;> simp [exp_start]

theorem attemptRows_take (W R fuel : ℕ) (bits : List Bool) :
    attemptRows W R fuel (bits.take (fuel * (R * W))) = attemptRows W R fuel bits := by
  rw [attemptRows, attemptRows, chunkRows_take]

theorem attemptRows_ofFn (W R fuel : ℕ) (s : Fin (fuel * (R * W)) → Bool) :
    attemptRows W R fuel (List.ofFn s) =
      List.ofFn (fun i : Fin fuel => seedBlocks (fun (k : Fin R) (m : Fin W) =>
        s (finProdFinEquiv (i, finProdFinEquiv (k, m))))) := by
  rw [attemptRows, chunkRows_ofFn, seedBlocks, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact chunkRows_ofFn W R (fun j => s (finProdFinEquiv (i, j)))

/-- **Law of the retries over paths from a uniform flat seed.** On a uniform seed of
`M ≥ fuel * (R * W)` bits, every statistic of the outcome of `retryPaths` on the attempts of the
seed averages to its expectation under the project's `retryWith` over `samplePath` with
`blockLaw`. -/
theorem retry_paths_law_seed {σ : Type} (code : σ → List Bool) (a s : σ) (step : ℕ → σ → Law σ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (step t x)) + 1 ≤ W) (R : ℕ)
    (pass : σ → Bool) (passW : List Bool → Bool) (hpass : ∀ x, passW (code x) = pass x)
    (G : Option (List Bool) → ℝ) (fuel M : ℕ) (hM : fuel * (R * W) ≤ M) :
    (∑ r : Fin M → Bool,
        G (retryPaths rowsOf (code a) (code s) passW (attemptRows W R fuel (List.ofFn r)))) /
        (2:ℝ)^M =
      expect (@retryWith Law lawMonad σ (fun _ => @samplePath Law lawMonad σ (blockLaw a) s step R)
        pass fuel) (fun o => G (o.map code)) := by
  have h1 := sum_take M (fuel * (R * W))
    (fun l => G (retryPaths rowsOf (code a) (code s) passW (attemptRows W R fuel l))) hM
  beta_reduce at h1
  simp only [attemptRows_take] at h1
  rw [h1]
  simp only [attemptRows_ofFn]
  have h2 := sum_flat fuel (R * W) (fun u => G (retryPaths rowsOf (code a) (code s) passW
    (List.ofFn (fun i : Fin fuel => seedBlocks (fun (k : Fin R) (m : Fin W) =>
      u i (finProdFinEquiv (k, m)))))))
  beta_reduce at h2
  rw [h2]
  have h3 := Equiv.sum_comp (Equiv.piCongrRight (fun _ : Fin fuel =>
      (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
        (Equiv.curry (Fin R) (Fin W) Bool)))
    (fun r : Fin fuel → Fin R → Fin W → Bool =>
      G (retryPaths rowsOf (code a) (code s) passW (List.ofFn (fun i => seedBlocks (r i)))))
  rw [show (∑ u : Fin fuel → Fin (R * W) → Bool, G (retryPaths rowsOf (code a) (code s) passW
      (List.ofFn (fun i : Fin fuel => seedBlocks (fun (k : Fin R) (m : Fin W) =>
        u i (finProdFinEquiv (k, m))))))) =
      ∑ r : Fin fuel → Fin R → Fin W → Bool,
        G (retryPaths rowsOf (code a) (code s) passW (List.ofFn (fun i => seedBlocks (r i))))
    from h3]
  rw [← retry_paths_law code a s step rowsOf hrows W hW R pass passW hpass G fuel]
  have e : (2:ℝ)^M = 2^(M - fuel * (R * W)) * (((2:ℝ)^W)^R)^fuel := by
    have h4 : (((2:ℝ)^W)^R)^fuel = 2^(fuel * (R * W)) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [h4, ← pow_add, Nat.sub_add_cancel hM]
  rw [e, mul_div_mul_left _ _ (by positivity)]

/-- **Law of the plan sampler from a uniform flat seed.** With a word test `passW` for `trialPass`
and a word map `centersOf` for the centers, every statistic of the encoded outcome of the retry
machine on a uniform seed of `M ≥ fuel * (R * W)` bits averages to its expectation under the
project's `drawPlan` with `blockLaw`, `R` the number of rounds. -/
theorem drawPlan_law_seed {X σ : Type} [DecidableEq X] (code : σ → List Bool)
    (codeF : Finset X → List Bool) (a : σ) (P : Plan X σ)
    (d : X → X → ℚ) (C G : Finset X) (k c fuel : ℕ) (β L : ℚ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (P.step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (P.step t x)) + 1 ≤ W)
    (passW : List Bool → Bool) (hpass : ∀ x, passW (code x) = trialPass P d C G k c β L x)
    (centersOf : List Bool → List Bool) (hcent : ∀ x, centersOf (code x) = codeF (P.centers x))
    (F : List Bool → ℝ) (M : ℕ) (hM : fuel * (P.rounds * W) ≤ M) :
    (∑ r : Fin M → Bool, F (encodeOutcome ((retryPaths rowsOf (code a) (code P.startState) passW
        (attemptRows W P.rounds fuel (List.ofFn r))).map centersOf))) / (2:ℝ)^M =
      expect (@drawPlan Law lawMonad σ X _ (blockLaw a) P d C G k c fuel β L)
        (fun o => F (encodeOutcome (o.map codeF))) := by
  have h := retry_paths_law_seed code a P.startState P.step rowsOf hrows W hW P.rounds
    (trialPass P d C G k c β L) passW hpass (fun o => F (encodeOutcome (o.map centersOf))) fuel M hM
  beta_reduce at h
  rw [h]
  change _ = expect (bind (@retryWith Law lawMonad σ
      (fun _ => @samplePath Law lawMonad σ (blockLaw a) P.startState P.step P.rounds)
      (trialPass P d C G k c β L) fuel) (fun o => start (o.map P.centers))) _
  rw [tower]
  congr 1
  funext o
  rw [exp_start, Option.map_map, Option.map_map]
  congr 3
  funext x
  exact hcent x

#print axioms retryWith_paths
#print axioms drawPlan_paths
#print axioms drawPlan_seed
#print axioms retry_paths_law
#print axioms retry_paths_law_seed
#print axioms drawPlan_law_seed

/-- **Law of the plan sampler from a uniform flat seed, for statistics of the optional centers
word.** -/
theorem drawPlan_law_option {X σ : Type} [DecidableEq X] (code : σ → List Bool)
    (codeF : Finset X → List Bool) (a : σ) (P : Plan X σ)
    (d : X → X → ℚ) (C G : Finset X) (k c fuel : ℕ) (β L : ℚ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t x, rowsOf t (code x) = codedTable code (P.step t x))
    (W : ℕ) (hW : ∀ t x, Nat.log2 (ticketDen (P.step t x)) + 1 ≤ W)
    (passW : List Bool → Bool) (hpass : ∀ x, passW (code x) = trialPass P d C G k c β L x)
    (centersOf : List Bool → List Bool) (hcent : ∀ x, centersOf (code x) = codeF (P.centers x))
    (H : Option (List Bool) → ℝ) (M : ℕ) (hM : fuel * (P.rounds * W) ≤ M) :
    (∑ r : Fin M → Bool, H ((retryPaths rowsOf (code a) (code P.startState) passW
        (attemptRows W P.rounds fuel (List.ofFn r))).map centersOf)) / (2:ℝ)^M =
      expect (@drawPlan Law lawMonad σ X _ (blockLaw a) P d C G k c fuel β L)
        (fun o => H (o.map codeF)) := by
  have h := retry_paths_law_seed code a P.startState P.step rowsOf hrows W hW P.rounds
    (trialPass P d C G k c β L) passW hpass (fun o => H (o.map centersOf)) fuel M hM
  beta_reduce at h
  rw [h]
  change _ = expect (bind (@retryWith Law lawMonad σ
      (fun _ => @samplePath Law lawMonad σ (blockLaw a) P.startState P.step P.rounds)
      (trialPass P d C G k c β L) fuel) (fun o => start (o.map P.centers))) _
  rw [tower]
  congr 1
  funext o
  rw [exp_start, Option.map_map, Option.map_map]
  congr 2
  funext x
  exact hcent x

/-! ## Answers to a list of queries

`collectWith f gs segs` answers the queries in order, query `g` reading its own segment of the seed
through `f g` (computed on Lean 4.34.1 by `collectRun`, `collectRun_pack`). `collect_law`: when each
`f g` on a uniform segment has the law of `draw g`, the collection on independent uniform segments
has the law of the project's `collectAnswers draw` (`collectLaw`). `collect_law_seed` cuts the
segments from one uniform flat seed, and `drawExact_law_seed` gives the law of the project's
`drawExact`, the collection followed by `finishTable`. -/

theorem seedBlocks_consEquiv {n W : ℕ} (first : Fin W → Bool) (rest : Fin n → Fin W → Bool) :
    seedBlocks ((Fin.consEquiv (fun _ : Fin (n+1) => Fin W → Bool)) (first, rest)) =
      List.ofFn first :: seedBlocks rest := by
  simp only [seedBlocks, List.ofFn_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]

/-- Collection over coded queries. -/
theorem collectWith_map {G G' A : Type} (f : G → List Bool → Option A)
    (f' : G' → List Bool → Option A) (code : G → G') :
    ∀ (gs : List G) (segs : List (List Bool)), (∀ g ∈ gs, ∀ s, f' (code g) s = f g s) →
      collectWith f' (gs.map code) segs =
        (collectWith f gs segs).map (List.map (fun p => (code p.1, p.2)))
  | [], _, _ => by simp [collectWith]
  | _ :: _, [], _ => by simp [collectWith]
  | g :: gs, s :: segs, h => by
    have ih := collectWith_map f f' code gs segs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    simp only [List.map_cons, collectWith, h g (List.mem_cons_self ..)]
    cases f g s with
    | none => rfl
    | some x =>
      simp only [ih, Option.map_map]
      congr 1

/-- **Law of the collection on independent uniform segments.** When every query `g` of `gs`,
answered by `f g` on a uniform segment of `M` bits, has the law of `draw g` with answers coded by
`codeA`, the collection on `gs.length` independent uniform segments has the law of the project's
`collectAnswers draw gs`. -/
theorem collect_law {G A B : Type} (f : G → List Bool → Option B) (draw : G → Law (Option A))
    (codeA : A → B) (M : ℕ) :
    ∀ (gs : List G), (∀ g ∈ gs, ∀ H : Option B → ℝ,
      (∑ r : Fin M → Bool, H (f g (List.ofFn r))) / (2:ℝ)^M =
        expect (draw g) (fun o => H (o.map codeA))) →
    ∀ F : Option (List (G × B)) → ℝ,
      (∑ r : Fin gs.length → Fin M → Bool, F (collectWith f gs (seedBlocks r))) /
          ((2:ℝ)^M)^gs.length =
        expect (collectLaw draw gs) (fun o => F (o.map (List.map (fun p => (p.1, codeA p.2)))))
  | [], _, F => by
    simp [collectWith, collectLaw, collectAnswers, lawMonad, exp_start]
    exact (exp_start _ _).symm
  | g :: gs, hf, F => by
    have hg := hf g (List.mem_cons_self ..)
    have ih := collect_law f draw codeA M gs (fun g' hg' => hf g' (List.mem_cons_of_mem _ hg'))
    set N : ℝ := ((2:ℝ)^M)^gs.length with hN
    have hNpos : 0 < N := by positivity
    have hcard : (Fintype.card (Fin gs.length → Fin M → Bool) : ℝ) = N := by
      simp [hN, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    set H : Option B → ℝ := fun o => o.elim (F none) (fun x =>
      (∑ rest : Fin gs.length → Fin M → Bool,
        F ((collectWith f gs (seedBlocks rest)).map (fun xs => (g, x) :: xs))) / N) with hH
    have hsplit : ∀ r0 : Fin M → Bool,
        (∑ rest : Fin gs.length → Fin M → Bool,
          F (collectWith f (g :: gs) (List.ofFn r0 :: seedBlocks rest))) =
          N * H (f g (List.ofFn r0)) := by
      intro r0
      cases h : f g (List.ofFn r0) with
      | none =>
        simp only [collectWith, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hH,
          Option.elim]
      | some x =>
        simp only [collectWith, h, hH, Option.elim]
        field_simp
    have hsum : (∑ r : Fin (gs.length + 1) → Fin M → Bool,
        F (collectWith f (g :: gs) (seedBlocks r))) =
        ∑ r0 : Fin M → Bool, N * H (f g (List.ofFn r0)) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (gs.length + 1) => Fin M → Bool)),
        Fintype.sum_prod_type]
      simp only [seedBlocks_consEquiv]
      exact Finset.sum_congr rfl (fun r0 _ => hsplit r0)
    show (∑ r : Fin (gs.length + 1) → Fin M → Bool,
        F (collectWith f (g :: gs) (seedBlocks r))) / ((2:ℝ)^M)^(gs.length + 1) = _
    rw [hsum, ← Finset.mul_sum, pow_succ, mul_div_mul_left _ _ hNpos.ne', hg H,
      show collectLaw draw (g :: gs) = _ from collectLaw_cons draw g gs, tower]
    congr 1
    funext o
    cases o with
    | none => simp [hH, exp_start]
    | some x =>
      have h2 := ih (fun o => F (o.map (fun xs => (g, codeA x) :: xs)))
      beta_reduce at h2
      simp only [Option.map_some, hH, Option.elim]
      rw [h2, tower]
      congr 1
      funext xs
      rw [exp_start]
      cases xs <;> simp

/-- **Law of the collection from a uniform flat seed.** The segments are the `gs.length`
consecutive segments of `M` bits of a uniform seed of `K ≥ gs.length * M` bits. -/
theorem collect_law_seed {G A B : Type} (f : G → List Bool → Option B)
    (draw : G → Law (Option A)) (codeA : A → B) (M : ℕ) (gs : List G)
    (hf : ∀ g ∈ gs, ∀ H : Option B → ℝ,
      (∑ r : Fin M → Bool, H (f g (List.ofFn r))) / (2:ℝ)^M =
        expect (draw g) (fun o => H (o.map codeA)))
    (F : Option (List (G × B)) → ℝ) (K : ℕ) (hK : gs.length * M ≤ K) :
    (∑ r : Fin K → Bool, F (collectWith f gs (chunkRows M gs.length (List.ofFn r)))) / (2:ℝ)^K =
      expect (collectLaw draw gs) (fun o => F (o.map (List.map (fun p => (p.1, codeA p.2))))) := by
  have h1 := sum_take K (gs.length * M)
    (fun l => F (collectWith f gs (chunkRows M gs.length l))) hK
  beta_reduce at h1
  simp only [chunkRows_take] at h1
  rw [h1]
  simp only [chunkRows_ofFn]
  have h2 := sum_flat gs.length M (fun u => F (collectWith f gs (seedBlocks u)))
  beta_reduce at h2
  rw [h2, ← collect_law f draw codeA M gs hf F]
  have e : (2:ℝ)^K = 2^(K - gs.length * M) * ((2:ℝ)^M)^gs.length := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm M, Nat.sub_add_cancel hK]
  rw [e, mul_div_mul_left _ _ (by positivity)]

/-- **Law of the exact sampler from a uniform flat seed.** The queries are the project's
`queryList`, coded by `codeG`; query `g` is answered by `fW (codeG g)` on its own segment of `M`
bits, with the law of `draw g` (answers coded by `codeA`); and `finishW` computes the coded
`finishTable` from the coded answers. Then every statistic of the finished collection on a
uniform seed of `K ≥ (queryList d F t).length * M` bits averages to its expectation under the
project's `drawExact draw`. -/
theorem drawExact_law_seed {X B O : Type} [LinearOrder X]
    (draw : Finset X → Law (Option (Finset X))) (codeG : Finset X → List Bool)
    (fW : List Bool → List Bool → Option B) (codeA : Finset X → B) (M : ℕ)
    (d : X → X → ℚ) (C F : Finset X) (k t c : ℕ)
    (hf : ∀ g ∈ queryList d F t, ∀ H : Option B → ℝ,
      (∑ r : Fin M → Bool, H (fW (codeG g) (List.ofFn r))) / (2:ℝ)^M =
        expect (draw g) (fun o => H (o.map codeA)))
    (finishW : List (List Bool × B) → O) (codeO : Finset X → O)
    (hfinish : ∀ answers : List (Finset X × Finset X),
      finishW (answers.map (fun p => (codeG p.1, codeA p.2))) =
        codeO (finishTable d C F k t c answers))
    (S : Option O → ℝ) (K : ℕ) (hK : (queryList d F t).length * M ≤ K) :
    (∑ r : Fin K → Bool, S ((collectWith fW ((queryList d F t).map codeG)
        (chunkRows M (queryList d F t).length (List.ofFn r))).map finishW)) / (2:ℝ)^K =
      expect (@drawExact Law lawMonad X _ draw d C F k t c) (fun o => S (o.map codeO)) := by
  have hmap : ∀ segs, collectWith fW ((queryList d F t).map codeG) segs =
      (collectWith (fun g => fW (codeG g)) (queryList d F t) segs).map
        (List.map (fun p => (codeG p.1, p.2))) :=
    fun segs => collectWith_map (fun g => fW (codeG g)) fW codeG (queryList d F t) segs
      (fun _ _ _ => rfl)
  simp only [hmap]
  have h := collect_law_seed (fun g => fW (codeG g)) draw codeA M (queryList d F t) hf
    (fun o => S ((o.map (List.map (fun p => (codeG p.1, p.2)))).map finishW)) K hK
  beta_reduce at h
  rw [h]
  change _ = expect (bind (collectLaw draw (queryList d F t))
    (fun a => start (a.map (finishTable d C F k t c)))) _
  rw [tower]
  congr 1
  funext o
  rw [exp_start]
  cases o with
  | none => rfl
  | some answers =>
    simp only [Option.map_some, List.map_map, Function.comp_def]
    rw [hfinish]

#print axioms drawPlan_law_option
#print axioms collectWith_map
#print axioms collect_law
#print axioms collect_law_seed
#print axioms drawExact_law_seed

section
open KMeansPhysicalCopies KMeansLP
open scoped Classical

/-- **Law of the project's randomized exact algorithm from a uniform flat seed.** The queries are
the project's `queryList`, coded by `codeG`; query `G` is answered by `fW (codeG G)` on its own
segment of `M` bits. For a hard restriction its answers have the law of the project's `drawPlan`
for the restriction's ordered plan (as `drawPlan_law_option` gives for the retry machine over
paths); for any other restriction it answers `∅`, as `sampleRestriction` does. With `finishW`
computing the coded `finishTable` from the coded answers, every statistic of the finished
collection on a uniform seed of `K ≥ (queryList d F A.depth).length * M` bits averages to its
expectation under the project's `exactLaw`. -/
theorem exactLaw_seed {ε : ℝ} {X : Type} [LinearOrder X] [MetricSpace X]
    (A : RandomAccuracy ε) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ) = dist i j)
    (C F : Finset X) (k : ℕ) (labels : Finset X → Type) [∀ G, LinearOrder (labels G)]
    [∀ G, Fintype (labels G)]
    (build : ∀ G, HardRestriction C F k G →
      RestrictedGrid (labels G) X d C G k (2^A.plan.exponent) A.plan.error)
    (fuel : ℕ) {B O : Type} (codeG : Finset X → List Bool) (codeA : Finset X → B)
    (fW : List Bool → List Bool → Option B) (M : ℕ)
    (hhard : ∀ G ∈ queryList d F A.depth, ∀ hg : HardRestriction C F k G, ∀ H : Option B → ℝ,
      (∑ r : Fin M → Bool, H (fW (codeG G) (List.ofFn r))) / (2:ℝ)^M =
        expect (@drawPlan Law lawMonad _ X _ (blockLaw (build G hg).run.initial)
          ((build G hg).run.orderedPlan d ((build G hg).run.geometry d metric) A.plan.schedule
            (A.plan.schedule.threshold A.plan.error))
          d (build G hg).run.clients G k (A.plan.schedule.allowance A.plan.error) fuel A.threshold
          (dualValue (build G hg).run.clients G k
            (extendZero (build G hg).run.clients (build G hg).lp.α)
            (extendZero G (build G hg).lp.μ) (build G hg).lp.rent))
          (fun o => H (o.map codeA)))
    (heasy : ∀ G ∈ queryList d F A.depth, ¬ HardRestriction C F k G →
      ∀ s, fW (codeG G) s = some (codeA ∅))
    (finishW : List (List Bool × B) → O) (codeO : Finset X → O)
    (hfinish : ∀ answers : List (Finset X × Finset X),
      finishW (answers.map (fun p => (codeG p.1, codeA p.2))) =
        codeO (finishTable d C F k A.depth (A.plan.schedule.allowance A.plan.error) answers))
    (S : Option O → ℝ) (K : ℕ) (hK : (queryList d F A.depth).length * M ≤ K) :
    (∑ r : Fin K → Bool, S ((collectWith fW ((queryList d F A.depth).map codeG)
        (chunkRows M (queryList d F A.depth).length (List.ofFn r))).map finishW)) / (2:ℝ)^K =
      expect (exactLaw A d metric C F k labels build fuel) (fun o => S (o.map codeO)) := by
  have hf : ∀ g ∈ queryList d F A.depth, ∀ H : Option B → ℝ,
      (∑ r : Fin M → Bool, H (fW (codeG g) (List.ofFn r))) / (2:ℝ)^M =
        expect (sampleRestriction A d metric C F k labels build fuel g)
          (fun o => H (o.map codeA)) := by
    intro g hmem H
    by_cases hg : HardRestriction C F k g
    · have h : _ = _ := sampleRestriction_is_drawPlan A d metric C F k labels build g hg fuel
      rw [← h]
      exact hhard g hmem hg H
    · have h : sampleRestriction A d metric C F k labels build fuel g = start (some ∅) := by
        simp only [sampleRestriction, dif_neg hg]
      have hc : ∀ r : Fin M → Bool, H (fW (codeG g) (List.ofFn r)) = H (some (codeA ∅)) :=
        fun r => by rw [heasy g hmem hg]
      rw [h, exp_start, Finset.sum_congr rfl (fun r _ => hc r), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, Option.map_some]
      field_simp
  exact drawExact_law_seed (sampleRestriction A d metric C F k labels build fuel) codeG fW codeA M
    d C F k A.depth (A.plan.schedule.allowance A.plan.error) hf finishW codeO hfinish S K hK

#print axioms exactLaw_seed

end

/-! ## Rounds after the last one are never read -/

theorem samplePath_congr {σ : Type} (draw : Law σ → Law σ) (s : σ) (step step' : ℕ → σ → Law σ) :
    ∀ n, (∀ t < n, step t = step' t) →
      @samplePath Law lawMonad σ draw s step n = @samplePath Law lawMonad σ draw s step' n
  | 0, _ => rfl
  | n+1, h => by
    have ih := samplePath_congr draw s step step' n (fun t ht => h t (Nat.lt_succ_of_lt ht))
    show bind (@samplePath Law lawMonad σ draw s step n) (fun x => draw (step n x)) =
      bind (@samplePath Law lawMonad σ draw s step' n) (fun x => draw (step' n x))
    rw [ih, h n (Nat.lt_succ_self n)]

theorem pathStep_foldl_congr (rowsOf rowsOf' : ℕ → List Bool → List (ℕ × List Bool))
    (a : List Bool) :
    ∀ (rs : List (List Bool)) (acc : ℕ × List Bool),
      (∀ t, acc.1 ≤ t → t < acc.1 + rs.length → rowsOf t = rowsOf' t) →
      rs.foldl (pathStep rowsOf a) acc = rs.foldl (pathStep rowsOf' a) acc
  | [], _, _ => rfl
  | r :: rs, acc, h => by
    have h0 : rowsOf acc.1 = rowsOf' acc.1 := h acc.1 le_rfl (by simp)
    have hs : pathStep rowsOf a acc r = pathStep rowsOf' a acc r := by
      simp only [pathStep, h0]
    rw [List.foldl_cons, List.foldl_cons, hs]
    apply pathStep_foldl_congr rowsOf rowsOf' a rs
    intro t ht1 ht2
    have e : (pathStep rowsOf' a acc r).1 = acc.1 + 1 := rfl
    rw [e] at ht1 ht2
    exact h t (by omega) (by simp only [List.length_cons]; omega)

/-- A path of `rs.length` steps reads only the tables of the rounds `t < rs.length`. -/
theorem pathWord_congr (rowsOf rowsOf' : ℕ → List Bool → List (ℕ × List Bool)) (a w : List Bool)
    (rs : List (List Bool)) (h : ∀ t < rs.length, rowsOf t = rowsOf' t) :
    pathWord rowsOf a w rs = pathWord rowsOf' a w rs := by
  unfold pathWord
  rw [pathStep_foldl_congr rowsOf rowsOf' a rs (0, w)
    (fun t _ ht => h t (by simpa using ht))]

theorem retryPaths_congr (rowsOf rowsOf' : ℕ → List Bool → List (ℕ × List Bool)) (a w : List Bool)
    (pass : List Bool → Bool) (R : ℕ) (h : ∀ t < R, rowsOf t = rowsOf' t) :
    ∀ rss : List (List (List Bool)), (∀ rs ∈ rss, rs.length ≤ R) →
      retryPaths rowsOf a w pass rss = retryPaths rowsOf' a w pass rss
  | [], _ => rfl
  | rs :: rss, hl => by
    have hp : pathWord rowsOf a w rs = pathWord rowsOf' a w rs :=
      pathWord_congr rowsOf rowsOf' a w rs
        (fun t ht => h t (lt_of_lt_of_le ht (hl rs (List.mem_cons_self ..))))
    have ih := retryPaths_congr rowsOf rowsOf' a w pass R h rss
      (fun rs' h' => hl rs' (List.mem_cons_of_mem _ h'))
    simp only [retryPaths, hp, ih]

theorem attemptRows_length_le (W R fuel : ℕ) (bits : List Bool) :
    ∀ rs ∈ attemptRows W R fuel bits, rs.length ≤ R := by
  intro rs hrs
  unfold attemptRows at hrs
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hrs
  simp [chunkRows]

theorem attemptRows_zero_rounds (W W' fuel : ℕ) (bits : List Bool) :
    attemptRows W 0 fuel bits = attemptRows W' 0 fuel bits := by
  simp [attemptRows, chunkRows]

theorem ticketDen_start {σ : Type} (x : σ) : ticketDen (start x) = 1 := rfl

theorem codedTable_start {σ : Type} (code : σ → List Bool) (x : σ) :
    codedTable code (start x) = [(1, code x)] := by
  unfold codedTable ticketTable
  rw [ticketDen_start]
  simp [ticketCount, start]

theorem log2_one_succ : Nat.log2 1 + 1 = 1 := by
  have h := (Nat.log2_lt (by norm_num : (1:ℕ) ≠ 0)).mpr (show 1 < 2^1 by norm_num)
  omega

/-- `drawPlan_law_option` with the table and block-length hypotheses only for the rounds
`t < P.rounds`, for a positive block length. -/
theorem drawPlan_law_option_lt_of_pos {X σ : Type} [DecidableEq X] (code : σ → List Bool)
    (codeF : Finset X → List Bool) (a : σ) (P : Plan X σ)
    (d : X → X → ℚ) (C G : Finset X) (k c fuel : ℕ) (β L : ℚ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t < P.rounds, ∀ x, rowsOf t (code x) = codedTable code (P.step t x))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : ∀ t < P.rounds, ∀ x, Nat.log2 (ticketDen (P.step t x)) + 1 ≤ W)
    (passW : List Bool → Bool) (hpass : ∀ x, passW (code x) = trialPass P d C G k c β L x)
    (centersOf : List Bool → List Bool) (hcent : ∀ x, centersOf (code x) = codeF (P.centers x))
    (H : Option (List Bool) → ℝ) (M : ℕ) (hM : fuel * (P.rounds * W) ≤ M) :
    (∑ r : Fin M → Bool, H ((retryPaths rowsOf (code a) (code P.startState) passW
        (attemptRows W P.rounds fuel (List.ofFn r))).map centersOf)) / (2:ℝ)^M =
      expect (@drawPlan Law lawMonad σ X _ (blockLaw a) P d C G k c fuel β L)
        (fun o => H (o.map codeF)) := by
  let P' : Plan X σ :=
    { P with step := fun t x => if t < P.rounds then P.step t x else start x }
  let rowsOf' : ℕ → List Bool → List (ℕ × List Bool) :=
    fun t w => if t < P.rounds then rowsOf t w else [(1, w)]
  have hrows' : ∀ t x, rowsOf' t (code x) = codedTable code (P'.step t x) := by
    intro t x
    by_cases ht : t < P.rounds
    · show (if t < P.rounds then rowsOf t (code x) else [(1, code x)]) =
        codedTable code (if t < P.rounds then P.step t x else start x)
      rw [if_pos ht, if_pos ht]
      exact hrows t ht x
    · show (if t < P.rounds then rowsOf t (code x) else [(1, code x)]) =
        codedTable code (if t < P.rounds then P.step t x else start x)
      rw [if_neg ht, if_neg ht, codedTable_start]
  have hW' : ∀ t x, Nat.log2 (ticketDen (P'.step t x)) + 1 ≤ W := by
    intro t x
    by_cases ht : t < P.rounds
    · show Nat.log2 (ticketDen (if t < P.rounds then P.step t x else start x)) + 1 ≤ W
      rw [if_pos ht]
      exact hW t ht x
    · show Nat.log2 (ticketDen (if t < P.rounds then P.step t x else start x)) + 1 ≤ W
      rw [if_neg ht, ticketDen_start, log2_one_succ]
      exact hW1
  have h := drawPlan_law_option code codeF a P' d C G k c fuel β L rowsOf' hrows' W hW' passW
    hpass centersOf hcent H M hM
  have hret : ∀ bits, retryPaths rowsOf' (code a) (code P.startState) passW
      (attemptRows W P.rounds fuel bits) =
      retryPaths rowsOf (code a) (code P.startState) passW (attemptRows W P.rounds fuel bits) := by
    intro bits
    refine retryPaths_congr rowsOf' rowsOf (code a) (code P.startState) passW P.rounds ?_ _
      (attemptRows_length_le W P.rounds fuel bits)
    intro t ht
    funext w
    show (if t < P.rounds then rowsOf t w else [(1, w)]) = rowsOf t w
    rw [if_pos ht]
  have hdraw : @drawPlan Law lawMonad σ X _ (blockLaw a) P' d C G k c fuel β L =
      @drawPlan Law lawMonad σ X _ (blockLaw a) P d C G k c fuel β L := by
    have hpath : @samplePath Law lawMonad σ (blockLaw a) P.startState P'.step P.rounds =
        @samplePath Law lawMonad σ (blockLaw a) P.startState P.step P.rounds := by
      refine samplePath_congr (blockLaw a) P.startState P'.step P.step P.rounds ?_
      intro t ht
      funext x
      show (if t < P.rounds then P.step t x else start x) = P.step t x
      rw [if_pos ht]
    show bind (@retryWith Law lawMonad σ
        (fun _ => @samplePath Law lawMonad σ (blockLaw a) P.startState P'.step P.rounds)
        (trialPass P d C G k c β L) fuel) (fun o => start (o.map P.centers)) =
      bind (@retryWith Law lawMonad σ
        (fun _ => @samplePath Law lawMonad σ (blockLaw a) P.startState P.step P.rounds)
        (trialPass P d C G k c β L) fuel) (fun o => start (o.map P.centers))
    rw [hpath]
  have hP : P'.rounds = P.rounds := rfl
  have hs : P'.startState = P.startState := rfl
  rw [hP, hs] at h
  simp only [hret] at h
  rw [h, hdraw]

/-- **Law of the plan sampler from a uniform flat seed, rounds before the last only.** As
`drawPlan_law_option`, with the table and block-length hypotheses only for the rounds
`t < P.rounds` that the plan executes. -/
theorem drawPlan_law_option_lt {X σ : Type} [DecidableEq X] (code : σ → List Bool)
    (codeF : Finset X → List Bool) (a : σ) (P : Plan X σ)
    (d : X → X → ℚ) (C G : Finset X) (k c fuel : ℕ) (β L : ℚ)
    (rowsOf : ℕ → List Bool → List (ℕ × List Bool))
    (hrows : ∀ t < P.rounds, ∀ x, rowsOf t (code x) = codedTable code (P.step t x))
    (W : ℕ) (hW : ∀ t < P.rounds, ∀ x, Nat.log2 (ticketDen (P.step t x)) + 1 ≤ W)
    (passW : List Bool → Bool) (hpass : ∀ x, passW (code x) = trialPass P d C G k c β L x)
    (centersOf : List Bool → List Bool) (hcent : ∀ x, centersOf (code x) = codeF (P.centers x))
    (H : Option (List Bool) → ℝ) (M : ℕ) (hM : fuel * (P.rounds * W) ≤ M) :
    (∑ r : Fin M → Bool, H ((retryPaths rowsOf (code a) (code P.startState) passW
        (attemptRows W P.rounds fuel (List.ofFn r))).map centersOf)) / (2:ℝ)^M =
      expect (@drawPlan Law lawMonad σ X _ (blockLaw a) P d C G k c fuel β L)
        (fun o => H (o.map codeF)) := by
  rcases Nat.eq_zero_or_pos W with hW0 | hWpos
  · have hR : P.rounds = 0 := by
      by_contra hR
      have h0 := hW 0 (Nat.pos_of_ne_zero hR) P.startState
      omega
    have hA : ∀ bits, attemptRows W P.rounds fuel bits = attemptRows 1 P.rounds fuel bits := by
      intro bits
      rw [hR]
      exact attemptRows_zero_rounds W 1 fuel bits
    simp only [hA]
    exact drawPlan_law_option_lt_of_pos code codeF a P d C G k c fuel β L rowsOf hrows 1 le_rfl
      (fun t ht => absurd ht (by rw [hR]; exact Nat.not_lt_zero t)) passW hpass centersOf hcent H M
      (by rw [hR]; simp)
  · exact drawPlan_law_option_lt_of_pos code codeF a P d C G k c fuel β L rowsOf hrows W hWpos hW
      passW hpass centersOf hcent H M hM

#print axioms samplePath_congr
#print axioms pathWord_congr
#print axioms drawPlan_law_option_lt

section Target
open KMeansPhysicalCopies KMeansLP
open scoped Classical

theorem expect_eq_zero {σ : Type} (l : Law σ) (f : σ → ℝ) (h : ∀ a ∈ l.atoms, f a.2 = 0) :
    expect l f = 0 := by
  unfold expect expList
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  rw [h a ha, mul_zero]

theorem mask_length {n : ℕ} (S : Finset (Fin n)) : (mask S).length = n := by
  simp [mask]

theorem metricInput_n_pos (I : MetricInput) : 0 < I.n :=
  lt_of_lt_of_le I.positive (I.capacity.trans (by simpa using Finset.card_le_univ I.facilities))

/-- The number of queries is polynomial in the input length for a fixed search depth. -/
theorem queryList_length_le (I : MetricInput) (t : ℕ) :
    (queryList I.d I.facilities t).length ≤ (1 + I.encode.length^2)^t := by
  have cap : I.facilities.card ≤ I.encode.length :=
    (show I.facilities.card ≤ I.n by simpa using Finset.card_le_univ I.facilities).trans
      I.dimension_length
  exact (queryList_bound I.d I.facilities t).trans (by gcongr)

/-- **The probability half of `RandomizedMetricKMeansTarget`, for fixed accuracy data.** Take
`A`, and a number `K` of retries per query with `3 ≤ K * A.success`, any grid family `build`
(labels `labels`), and a word-level sampler: queries coded by `codeG`, answers coded by `codeA`,
an answer function `fW` reading a segment of `M` bits, and a finishing function `finishW`. Assume
that on a uniform segment the answer to a hard query has the law of the project's `drawPlan` for
the restriction's ordered plan with `K * m` attempts (`m` the number of queries), that a query
that is not hard is answered by `∅`, and that `finishW` writes the mask of the project's
`finishTable`. Then on a seed of `L ≥ m * M` bits the output word `out s` (the empty word on a
timeout) is empty or a good mask for every seed, and it is nonempty on at least two thirds of
the seeds: the two conditions of `RandomizedMetricKMeansTarget` for the instance. -/
theorem seed_target_of {ε : ℝ} (hp : 0 < ε) (A : RandomAccuracy ε) (K : ℕ)
    (pay : 3 ≤ (K:ℝ) * A.success) (I : MetricInput)
    (labels : Finset (Fin I.n) → Type) [∀ G, LinearOrder (labels G)] [∀ G, Fintype (labels G)]
    (build : I.GridBuilder A.plan labels)
    {B : Type} (codeG : Finset (Fin I.n) → List Bool) (codeA : Finset (Fin I.n) → B)
    (fW : List Bool → List Bool → Option B) (M : ℕ) :
    letI : MetricSpace (Fin I.n) := I.space
    letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
    let Q := queryList I.d I.facilities A.depth
    (∀ G ∈ Q, ∀ hg : HardRestriction I.clients I.facilities I.k G, ∀ H : Option B → ℝ,
      (∑ r : Fin M → Bool, H (fW (codeG G) (List.ofFn r))) / (2:ℝ)^M =
        expect (@drawPlan Law lawMonad _ (Fin I.n) _ (blockLaw (build G hg).run.initial)
          ((build G hg).run.orderedPlan I.d ((build G hg).run.geometry I.d (fun _ _ => rfl))
            A.plan.schedule (A.plan.schedule.threshold A.plan.error))
          I.d (build G hg).run.clients G I.k (A.plan.schedule.allowance A.plan.error)
          (K * Q.length) A.threshold
          (dualValue (build G hg).run.clients G I.k
            (extendZero (build G hg).run.clients (build G hg).lp.α)
            (extendZero G (build G hg).lp.μ) (build G hg).lp.rent))
          (fun o => H (o.map codeA))) →
    (∀ G ∈ Q, ¬ HardRestriction I.clients I.facilities I.k G →
      ∀ s, fW (codeG G) s = some (codeA ∅)) →
    ∀ finishW : List (List Bool × B) → List Bool,
    (∀ answers : List (Finset (Fin I.n) × Finset (Fin I.n)),
      finishW (answers.map (fun p => (codeG p.1, codeA p.2))) =
        mask (finishTable I.d I.clients I.facilities I.k A.depth
          (A.plan.schedule.allowance A.plan.error) answers)) →
    ∀ L : ℕ, Q.length * M ≤ L →
    let out := fun s : Fin L → Bool =>
      ((collectWith fW (Q.map codeG) (chunkRows M Q.length (List.ofFn s))).map finishW).getD []
    (∀ s, out s = [] ∨ I.goodKMeansMask ε (out s)) ∧
      2 * Fintype.card (Fin L → Bool) ≤ 3 * (Finset.univ.filter (fun s => out s ≠ [])).card := by
  intro Q hhard heasy finishW hfinish L hL out
  letI : MetricSpace (Fin I.n) := I.space
  let law := exactLaw A I.d (fun _ _ => rfl) I.clients I.facilities I.k labels build (K * Q.length)
  let col : (Fin L → Bool) → Option (List Bool) := fun s =>
    (collectWith fW (Q.map codeG) (chunkRows M Q.length (List.ofFn s))).map finishW
  have hlaw : ∀ S : Option (List Bool) → ℝ,
      (∑ s : Fin L → Bool, S (col s)) / (2:ℝ)^L = expect law (fun o => S (o.map mask)) :=
    fun S => exactLaw_seed A I.d (fun _ _ => rfl) I.clients I.facilities I.k labels build
      (K * Q.length) codeG codeA fW M hhard heasy finishW mask hfinish S L hL
  -- every returned set of the project's law gives a good mask
  have hsound : ∀ w T, (w, some T) ∈ law.atoms → I.goodKMeansMask ε (mask T) := by
    intro w T hit
    have hne : ∀ O : Finset (Fin I.n), O.card = I.k → O.Nonempty :=
      fun O c => Finset.card_pos.mp (c ▸ I.positive)
    obtain ⟨O, sub, card⟩ := Finset.exists_subset_card_eq I.capacity
    have g := exact_sound A I.d (fun _ _ => rfl) I.clients I.facilities I.k labels build hp
      KReplay.verified_kernel (K * Q.length) w T hit O sub (hne O card) card
    show (mask T).length = I.n ∧ readMask I.n (mask T) ⊆ I.facilities ∧
      (readMask I.n (mask T)).card = I.k ∧ ∀ O ⊆ I.facilities, O.card = I.k →
        (rationalCost I.d I.clients (readMask I.n (mask T)) : ℝ) ≤
          (1 + 8 / Real.exp 1 + ε) * (rationalCost I.d I.clients O : ℝ)
    rw [readMask_mask]
    refine ⟨mask_length T, g.1, g.2.1, fun O' sub' card' => ?_⟩
    exact (exact_sound A I.d (fun _ _ => rfl) I.clients I.facilities I.k labels build hp
      KReplay.verified_kernel (K * Q.length) w T hit O' sub' (hne O' card') card').2.2.2
  -- hence every seed returns a good mask or times out
  let bad : Option (List Bool) → ℝ := fun o =>
    if ∃ w, o = some w ∧ ¬ I.goodKMeansMask ε w then 1 else 0
  have hbad : ∀ o, 0 ≤ bad o := fun o => by
    show 0 ≤ (if ∃ w, o = some w ∧ ¬ I.goodKMeansMask ε w then (1:ℝ) else 0)
    split_ifs <;> norm_num
  have hzero : expect law (fun o => bad (o.map mask)) = 0 := by
    apply expect_eq_zero
    rintro ⟨w, o⟩ ha
    cases o with
    | none =>
      show (if ∃ w, (none : Option (List Bool)) = some w ∧ ¬ I.goodKMeansMask ε w
        then (1:ℝ) else 0) = 0
      rw [if_neg]
      rintro ⟨w', hw', _⟩
      cases hw'
    | some T =>
      have good := hsound w T ha
      show (if ∃ w', some (mask T) = some w' ∧ ¬ I.goodKMeansMask ε w'
        then (1:ℝ) else 0) = 0
      rw [if_neg]
      rintro ⟨w', hw', hng⟩
      cases hw'
      exact hng good
  have hsum : ∑ s : Fin L → Bool, bad (col s) = 0 := by
    have h := hlaw bad
    rw [hzero, div_eq_zero_iff] at h
    rcases h with h | h
    · exact h
    · exact absurd h (by positivity)
  have hgood : ∀ s w, col s = some w → I.goodKMeansMask ε w := by
    intro s w hw
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hbad (col s))).mp hsum s
      (Finset.mem_univ s)
    by_contra hng
    have h1 : bad (col s) = 1 := by
      show (if ∃ w, col s = some w ∧ ¬ I.goodKMeansMask ε w then (1:ℝ) else 0) = 1
      rw [if_pos ⟨w, hw, hng⟩]
    rw [h1] at h0
    exact one_ne_zero h0
  have hout : ∀ s, out s = (col s).getD [] := fun s => rfl
  refine ⟨fun s => ?_, ?_⟩
  · rw [hout]
    cases h : col s with
    | none => exact Or.inl rfl
    | some w => exact Or.inr (hgood s w h)
  · -- the seeds that time out
    have hnone : (∑ s : Fin L → Bool, (if (col s).isNone then (1:ℝ) else 0)) / (2:ℝ)^L ≤ 1/3 := by
      have h := hlaw (fun o => if o.isNone then (1:ℝ) else 0)
      rw [h]
      have e : (fun o : Option (Finset (Fin I.n)) =>
          if (o.map mask).isNone then (1:ℝ) else 0) = (fun o => if o.isNone then 1 else 0) := by
        funext o
        cases o <;> rfl
      rw [e]
      exact exact_timeout A I.d (fun _ _ => rfl) I.clients I.facilities I.k labels build hp
        KReplay.verified_kernel K pay
    rw [Finset.sum_boole] at hnone
    have hcard : Fintype.card (Fin L → Bool) = 2^L := by
      simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h3 : 3 * (Finset.univ.filter (fun s : Fin L → Bool => (col s).isNone)).card ≤ 2^L := by
      have h2 : (0:ℝ) < 2^L := by positivity
      rw [div_le_iff₀ h2] at hnone
      have h4 : (3:ℝ) * ((Finset.univ.filter (fun s : Fin L → Bool => (col s).isNone)).card : ℝ) ≤
          (2:ℝ)^L := by linarith
      exact_mod_cast h4
    have hfilter : Finset.univ.filter (fun s : Fin L → Bool => out s ≠ []) =
        Finset.univ.filter (fun s : Fin L → Bool => ¬ (col s).isNone) := by
      apply Finset.filter_congr
      intro s _
      rw [hout]
      cases h : col s with
      | none => simp
      | some w =>
        have hl : w.length = I.n := (hgood s w h).1
        have hw : w ≠ [] := by
          intro hw
          rw [hw] at hl
          exact absurd hl.symm (Nat.pos_iff_ne_zero.mp (metricInput_n_pos I))
        simp [hw]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin L → Bool))) (fun s => (col s).isNone)
    rw [Finset.card_univ, hcard] at hsplit
    rw [hfilter, hcard]
    omega

#print axioms seed_target_of

/-- For each accuracy there are accuracy data `A` and a number `K` of retries per query with
`3 ≤ K * A.success`, as `seed_target_of` asks. -/
theorem accuracy_retries {ε : ℝ} (hp : 0 < ε) :
    ∃ (A : RandomAccuracy ε) (K : ℕ), 3 ≤ (K:ℝ) * A.success := by
  obtain ⟨A⟩ := random_accuracy ε hp
  obtain ⟨K, big⟩ := exists_nat_gt (3 / A.success)
  exact ⟨A, K, ((div_lt_iff₀ (A.success_pos hp)).mp big).le⟩

open RoundingTable in
/-- `program_block_bits` for any grid family: in the rounds `r < A.plan.schedule.rounds` of a
hard restriction, one ticket block uses at most `programBlockBits Δ K N` fair bits. -/
theorem grids_block_bits {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε)
    (grids : I.BudgetedGrids A.plan)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)
    (r : ℕ) (hr : r < A.plan.schedule.rounds)
    (u : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent)) :
    letI : MetricSpace (Fin I.n) := I.space
    let U := (grids.build G hg).run
    let S := A.plan.schedule
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S (S.threshold A.plan.error)
    Nat.log2 (ticketDen (P.step r u)) + 1 ≤
      programBlockBits (2^A.plan.exponent) (scheduleWidth A.plan.schedule) I.encode.length := by
  intro U S P
  letI : MetricSpace (Fin I.n) := I.space
  dsimp only [P, PreparedRun.orderedPlan]
  have hk : I.k ≤ I.encode.length := I.capacity.trans
    ((show I.facilities.card ≤ I.n by simpa using Finset.card_le_univ I.facilities).trans
      I.dimension_length)
  have count : Fintype.card (Fin (grids.count G)) * 2^A.plan.exponent ≤
      (I.encode.length * 2^A.plan.exponent + 4) * 2^A.plan.exponent := by
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((grids.bound G).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 4))
  obtain ⟨wτ, wp, wφ, wΔ⟩ := scheduleWidth_spec A.plan.schedule r hr
  have hw : max I.encode.length (max (ratWord (A.plan.schedule.clock r).τ).length
      (Computability.encodeNat (2^A.plan.exponent)).length) ≤
      I.encode.length + scheduleWidth A.plan.schedule :=
    max_le (Nat.le_add_right _ _) ((max_le wτ wΔ).trans (Nat.le_add_left _ _))
  refine (orderedRound_block_bits_input I U.site u (U.geometry I.d (fun _ _ => rfl)) (S.clock r) _
    (fun _ _ => rfl)).trans ?_
  unfold programBlockBits
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 8
    (Nat.pow_le_pow_left (Nat.add_le_add_right count 1) 12)) (rowWidth_mono count hw wp wφ)) 1

open RoundingTable in
/-- **The probability half of `RandomizedMetricKMeansTarget` for samplers over the physical
paths.** As `seed_target_of`, for a grid family `grids`, with the answer to a hard query `G` given
by the retry machine's word function: `retryPaths` over the attempts of its segment, with `R`
rounds of `W = programBlockBits Δ K N` bits each and `K * m` attempts, from the coded initial
state, with tables `rowsOf G`, pass test `passW G` and centers map `centersOf G`. The hypotheses
on these word functions are only about coded states: `rowsOf G t` writes the coded ticket table
of round `t < R`, `passW G` is the project's `trialPass` and `centersOf G` codes the centers. -/
theorem seed_target_paths_of {ε : ℝ} (hp : 0 < ε) (A : RandomAccuracy ε) (K : ℕ)
    (pay : 3 ≤ (K:ℝ) * A.success) (I : MetricInput) (grids : I.BudgetedGrids A.plan)
    (codeG codeF : Finset (Fin I.n) → List Bool)
    (code : ∀ G : Finset (Fin I.n),
      State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent) → List Bool)
    (rowsOf : Finset (Fin I.n) → ℕ → List Bool → List (ℕ × List Bool))
    (passW : Finset (Fin I.n) → List Bool → Bool)
    (centersOf : Finset (Fin I.n) → List Bool → List Bool)
    (fW : List Bool → List Bool → Option (List Bool)) (M : ℕ) :
    letI : MetricSpace (Fin I.n) := I.space
    letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
    let Q := queryList I.d I.facilities A.depth
    let R := A.plan.schedule.rounds
    let W := programBlockBits (2^A.plan.exponent) (scheduleWidth A.plan.schedule) I.encode.length
    (∀ G ∈ Q, ∀ hg : HardRestriction I.clients I.facilities I.k G,
      let D := grids.build G hg
      let U := D.run
      let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) A.plan.schedule
        (A.plan.schedule.threshold A.plan.error)
      let Ld := dualValue U.clients G I.k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ)
        D.lp.rent
      (∀ t < R, ∀ x, rowsOf G t (code G x) = codedTable (code G) (P.step t x)) ∧
      (∀ x, passW G (code G x) =
        trialPass P I.d U.clients G I.k (A.plan.schedule.allowance A.plan.error) A.threshold Ld x) ∧
      (∀ x, centersOf G (code G x) = codeF (P.centers x)) ∧
      ∀ seg, fW (codeG G) seg = (retryPaths (rowsOf G) (code G U.initial) (code G U.initial)
        (passW G) (attemptRows W R (K * Q.length) seg)).map (centersOf G)) →
    (∀ G ∈ Q, ¬ HardRestriction I.clients I.facilities I.k G →
      ∀ s, fW (codeG G) s = some (codeF ∅)) →
    (K * Q.length) * (R * W) ≤ M →
    ∀ finishW : List (List Bool × List Bool) → List Bool,
    (∀ answers : List (Finset (Fin I.n) × Finset (Fin I.n)),
      finishW (answers.map (fun p => (codeG p.1, codeF p.2))) =
        mask (finishTable I.d I.clients I.facilities I.k A.depth
          (A.plan.schedule.allowance A.plan.error) answers)) →
    ∀ L : ℕ, Q.length * M ≤ L →
    let out := fun s : Fin L → Bool =>
      ((collectWith fW (Q.map codeG) (chunkRows M Q.length (List.ofFn s))).map finishW).getD []
    (∀ s, out s = [] ∨ I.goodKMeansMask ε (out s)) ∧
      2 * Fintype.card (Fin L → Bool) ≤ 3 * (Finset.univ.filter (fun s => out s ≠ [])).card := by
  intro Q R W hplan heasy hM finishW hfinish L hL
  letI : MetricSpace (Fin I.n) := I.space
  letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
  refine seed_target_of hp A K pay I (fun G => Fin (grids.count G)) grids.build codeG codeF fW M
    ?_ heasy finishW hfinish L hL
  intro G hG hg H
  obtain ⟨hrows, hpass, hcent, hfW⟩ := hplan G hG hg
  simp only [hfW]
  exact drawPlan_law_option_lt (code G) codeF (grids.build G hg).run.initial _ I.d _ G I.k _
    (K * Q.length) A.threshold _ (rowsOf G) hrows W
    (fun t ht x => grids_block_bits I A grids G hg t ht x) (passW G) hpass (centersOf G) hcent H M hM

/-- The seed segment of one query: `K * (1 + N^2)^depth` attempts of `R` rows of
`programBlockBits Δ K' N` bits. -/
def segLength {ε : ℝ} (A : RandomAccuracy ε) (K N : ℕ) : ℕ :=
  (K * (1 + N^2)^A.depth) * (A.plan.schedule.rounds *
    RoundingTable.programBlockBits (2^A.plan.exponent) (RoundingTable.scheduleWidth A.plan.schedule) N)

/-- The seed: one segment for each of at most `(1 + N^2)^depth` queries. -/
def seedLength {ε : ℝ} (A : RandomAccuracy ε) (K N : ℕ) : ℕ :=
  (1 + N^2)^A.depth * segLength A K N

theorem segLength_ge {ε : ℝ} (A : RandomAccuracy ε) (K : ℕ) (I : MetricInput) :
    (K * (queryList I.d I.facilities A.depth).length) * (A.plan.schedule.rounds *
      RoundingTable.programBlockBits (2^A.plan.exponent)
        (RoundingTable.scheduleWidth A.plan.schedule) I.encode.length) ≤
      segLength A K I.encode.length := by
  unfold segLength
  have h := queryList_length_le I A.depth
  gcongr

theorem seedLength_ge {ε : ℝ} (A : RandomAccuracy ε) (K : ℕ) (I : MetricInput) :
    (queryList I.d I.facilities A.depth).length * segLength A K I.encode.length ≤
      seedLength A K I.encode.length := by
  unfold seedLength
  have h := queryList_length_le I A.depth
  gcongr

#print axioms accuracy_retries
#print axioms grids_block_bits
#print axioms seed_target_paths_of
#print axioms segLength_ge
#print axioms seedLength_ge

/-! ### The seed length is a polynomial in the input length -/

section PolySeed
open Polynomial RoundingTable

/-- The polynomials of the widths of `ClaudeParallelRoundingTable`, written with the same
formulas. -/
noncomputable def trialWidthP (c w : Polynomial ℕ) : Polynomial ℕ :=
  32*(8*(c+2)*(w+2) + c*(w+8*(c+2)*(w+2)+w) + c + w + 2 + 1)

noncomputable def nodeWidthP (c w : Polynomial ℕ) : Polynomial ℕ := w + trialWidthP c w + w

noncomputable def graphWidthP (c b : Polynomial ℕ) : Polynomial ℕ := c*(c*b+2*((1+c*c)^2+1)^2)

noncomputable def branchWidthP (x y t : Polynomial ℕ) : Polynomial ℕ := t*(x+y+2*((1+t)^4+1)^2)

noncomputable def triggerWidthP (u x y : Polynomial ℕ) : Polynomial ℕ :=
  1 + branchWidthP x y u + branchWidthP x y (u*(u+1))

noncomputable def rowWidthP (u w x y : Polynomial ℕ) : Polynomial ℕ :=
  graphWidthP u (nodeWidthP u w) + triggerWidthP u x y

/-- The polynomial of `programBlockBits Δ K`. -/
noncomputable def programBlockBitsP (Δ K : ℕ) : Polynomial ℕ :=
  8*((X*C Δ+4)*C Δ+1)^12 * rowWidthP ((X*C Δ+4)*C Δ) (X+C K) (C K) (C K) + 1

theorem trialWidthP_eval (c w : Polynomial ℕ) (N : ℕ) :
    (trialWidthP c w).eval N = trialWidth (c.eval N) (w.eval N) := by
  simp [trialWidthP, trialWidth]

theorem nodeWidthP_eval (c w : Polynomial ℕ) (N : ℕ) :
    (nodeWidthP c w).eval N = nodeWidth (c.eval N) (w.eval N) := by
  simp [nodeWidthP, nodeWidth, trialWidthP_eval]

theorem graphWidthP_eval (c b : Polynomial ℕ) (N : ℕ) :
    (graphWidthP c b).eval N = graphWidth (c.eval N) (b.eval N) := by
  simp [graphWidthP, graphWidth]

theorem branchWidthP_eval (x y t : Polynomial ℕ) (N : ℕ) :
    (branchWidthP x y t).eval N = branchWidth (x.eval N) (y.eval N) (t.eval N) := by
  simp [branchWidthP, branchWidth]

theorem triggerWidthP_eval (u x y : Polynomial ℕ) (N : ℕ) :
    (triggerWidthP u x y).eval N = triggerWidth (u.eval N) (x.eval N) (y.eval N) := by
  simp [triggerWidthP, triggerWidth, branchWidthP_eval]

theorem rowWidthP_eval (u w x y : Polynomial ℕ) (N : ℕ) :
    (rowWidthP u w x y).eval N = rowWidth (u.eval N) (w.eval N) (x.eval N) (y.eval N) := by
  simp [rowWidthP, rowWidth, graphWidthP_eval, nodeWidthP_eval, triggerWidthP_eval]

theorem programBlockBitsP_eval (Δ K N : ℕ) :
    (programBlockBitsP Δ K).eval N = programBlockBits Δ K N := by
  simp [programBlockBitsP, programBlockBits, rowWidthP_eval]

/-- The polynomial of the seed length. -/
noncomputable def seedLengthP {ε : ℝ} (A : RandomAccuracy ε) (K : ℕ) : Polynomial ℕ :=
  (1 + X^2)^A.depth * ((C K * (1 + X^2)^A.depth) * (C A.plan.schedule.rounds *
    programBlockBitsP (2^A.plan.exponent) (scheduleWidth A.plan.schedule)))

theorem seedLengthP_eval {ε : ℝ} (A : RandomAccuracy ε) (K N : ℕ) :
    (seedLengthP A K).eval N = seedLength A K N := by
  simp [seedLengthP, seedLength, segLength, programBlockBitsP_eval]

end PolySeed

open RoundingTable in
/-- **The probability half of `RandomizedMetricKMeansTarget`, with a polynomial seed.** For each
accuracy there are accuracy data `A`, a number `K` of retries per query and a polynomial `coins`
with `coins.eval N = seedLength A K N`, such that for every instance `I` and grid family
`grids` the following holds. Let `Q` be the project's query list, `R` the number of rounds,
`W = programBlockBits Δ K' N` the bits per row and `M = segLength A K N` the bits per query.
Take word functions with:
* for each hard query `G`: `rowsOf G t` writes the coded ticket table of round `t < R` of the
  restriction's ordered plan, `passW G` is `trialPass`, `centersOf G` codes the centers, and the
  answer `fW (codeG G) seg` is `retryPaths` over the `K * Q.length` attempts of its segment from
  the coded initial state (the function computed by `retryPathRun`/`planQuery` on Lean 4.34.1);
* for each other query: the answer is `∅`;
* `finishW` writes the mask of the project's `finishTable` from the coded answers.
Then the output `out s` on the seed `s` of `coins.eval N` bits, read as consecutive segments of
`M` bits (`collectRun` on Lean 4.34.1), followed by `finishW` and with the empty word for a
timeout, satisfies both conditions of `RandomizedMetricKMeansTarget` for `I`: every output is
empty or a good mask, and at least two thirds of the seeds give a nonempty output. -/
theorem seed_target_paths {ε : ℝ} (hp : 0 < ε) :
    ∃ (A : RandomAccuracy ε) (K : ℕ) (coins : Polynomial ℕ),
      (∀ N, coins.eval N = seedLength A K N) ∧
      ∀ (I : MetricInput) (grids : I.BudgetedGrids A.plan)
        (codeG codeF : Finset (Fin I.n) → List Bool)
        (code : ∀ G : Finset (Fin I.n),
          State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent) → List Bool)
        (rowsOf : Finset (Fin I.n) → ℕ → List Bool → List (ℕ × List Bool))
        (passW : Finset (Fin I.n) → List Bool → Bool)
        (centersOf : Finset (Fin I.n) → List Bool → List Bool)
        (fW : List Bool → List Bool → Option (List Bool)),
      letI : MetricSpace (Fin I.n) := I.space
      letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
      let Q := queryList I.d I.facilities A.depth
      let R := A.plan.schedule.rounds
      let W := programBlockBits (2^A.plan.exponent) (scheduleWidth A.plan.schedule) I.encode.length
      let M := segLength A K I.encode.length
      (∀ G ∈ Q, ∀ hg : HardRestriction I.clients I.facilities I.k G,
        let D := grids.build G hg
        let U := D.run
        let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) A.plan.schedule
          (A.plan.schedule.threshold A.plan.error)
        let Ld := dualValue U.clients G I.k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ)
          D.lp.rent
        (∀ t < R, ∀ x, rowsOf G t (code G x) = codedTable (code G) (P.step t x)) ∧
        (∀ x, passW G (code G x) =
          trialPass P I.d U.clients G I.k (A.plan.schedule.allowance A.plan.error) A.threshold
            Ld x) ∧
        (∀ x, centersOf G (code G x) = codeF (P.centers x)) ∧
        ∀ seg, fW (codeG G) seg = (retryPaths (rowsOf G) (code G U.initial) (code G U.initial)
          (passW G) (attemptRows W R (K * Q.length) seg)).map (centersOf G)) →
      (∀ G ∈ Q, ¬ HardRestriction I.clients I.facilities I.k G →
        ∀ s, fW (codeG G) s = some (codeF ∅)) →
      ∀ finishW : List (List Bool × List Bool) → List Bool,
      (∀ answers : List (Finset (Fin I.n) × Finset (Fin I.n)),
        finishW (answers.map (fun p => (codeG p.1, codeF p.2))) =
          mask (finishTable I.d I.clients I.facilities I.k A.depth
            (A.plan.schedule.allowance A.plan.error) answers)) →
      let Seed := Fin (coins.eval I.encode.length) → Bool
      let out := fun s : Seed =>
        ((collectWith fW (Q.map codeG) (chunkRows M Q.length (List.ofFn s))).map finishW).getD []
      (∀ s, out s = [] ∨ I.goodKMeansMask ε (out s)) ∧
        2 * Fintype.card Seed ≤ 3 * (Finset.univ.filter (fun s : Seed => out s ≠ [])).card := by
  obtain ⟨A, K, pay⟩ := accuracy_retries hp
  have hcoins := seedLengthP_eval A K
  refine ⟨A, K, seedLengthP A K, hcoins, ?_⟩
  intro I grids codeG codeF code rowsOf passW centersOf fW Q R W M hplan heasy finishW hfinish
  exact seed_target_paths_of hp A K pay I grids codeG codeF code rowsOf passW centersOf fW M
    hplan heasy (segLength_ge A K I) finishW hfinish ((seedLengthP A K).eval I.encode.length)
    (by rw [hcoins]; exact seedLength_ge A K I)

#print axioms programBlockBitsP_eval
#print axioms seedLengthP_eval
#print axioms seed_target_paths

/-! ### The remaining machine statement -/

/-- The same-source frame word is the project's frame. -/
theorem frameWord_eq : frameWord = KMeansHistory.frame := by
  funext v
  induction v with
  | nil => rfl
  | cons b bs ih => simp [frameWord, KMeansHistory.frame, ih]

open RoundingTable in
/-- **The remaining machine statement, for accuracy data `A` and `K` retries per query.** One
polynomial-time machine `run` with finite tape alphabets such that for every instance `I` there
are a grid family and word functions satisfying the hypotheses of `seed_target_paths`, and the
output of `run` on the framed instance followed by any seed word of `seedLength A K N` bits is the
output word of `seed_target_paths`: the answers `collectWith fW` to the coded queries on the
consecutive segments of `M = segLength A K N` bits, followed by `finishW`, and the empty word on
a timeout. On Lean 4.34.1, `ClaudeSamplerMachine.samplerRun_frame` gives this output for the
machine `samplerRun` from the equations of its component machines. -/
def SamplerRun {ε : ℝ} (A : RandomAccuracy ε) (K : ℕ) : Prop :=
  ∃ (run : List Bool → List Bool)
    (B : Turing.TM2ComputableInPolyTime bitEncoding bitEncoding run),
    (∀ a, Finite (B.tm.Γ a)) ∧ ∀ I : MetricInput,
      letI : MetricSpace (Fin I.n) := I.space
      letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
      let Q := queryList I.d I.facilities A.depth
      let R := A.plan.schedule.rounds
      let W := programBlockBits (2^A.plan.exponent) (scheduleWidth A.plan.schedule)
        I.encode.length
      let M := segLength A K I.encode.length
      ∃ (grids : I.BudgetedGrids A.plan) (codeG codeF : Finset (Fin I.n) → List Bool)
        (code : ∀ G : Finset (Fin I.n),
          State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent) → List Bool)
        (rowsOf : Finset (Fin I.n) → ℕ → List Bool → List (ℕ × List Bool))
        (passW : Finset (Fin I.n) → List Bool → Bool)
        (centersOf : Finset (Fin I.n) → List Bool → List Bool)
        (fW : List Bool → List Bool → Option (List Bool))
        (finishW : List (List Bool × List Bool) → List Bool),
        (∀ G ∈ Q, ∀ hg : HardRestriction I.clients I.facilities I.k G,
          let D := grids.build G hg
          let U := D.run
          let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) A.plan.schedule
            (A.plan.schedule.threshold A.plan.error)
          let Ld := dualValue U.clients G I.k (extendZero U.clients D.lp.α)
            (extendZero G D.lp.μ) D.lp.rent
          (∀ t < R, ∀ x, rowsOf G t (code G x) = codedTable (code G) (P.step t x)) ∧
          (∀ x, passW G (code G x) =
            trialPass P I.d U.clients G I.k (A.plan.schedule.allowance A.plan.error)
              A.threshold Ld x) ∧
          (∀ x, centersOf G (code G x) = codeF (P.centers x)) ∧
          ∀ seg, fW (codeG G) seg = (retryPaths (rowsOf G) (code G U.initial) (code G U.initial)
            (passW G) (attemptRows W R (K * Q.length) seg)).map (centersOf G)) ∧
        (∀ G ∈ Q, ¬ HardRestriction I.clients I.facilities I.k G →
          ∀ s, fW (codeG G) s = some (codeF ∅)) ∧
        (∀ answers : List (Finset (Fin I.n) × Finset (Fin I.n)),
          finishW (answers.map (fun p => (codeG p.1, codeF p.2))) =
            mask (finishTable I.d I.clients I.facilities I.k A.depth
              (A.plan.schedule.allowance A.plan.error) answers)) ∧
        ∀ bits : List Bool, bits.length = seedLength A K I.encode.length →
          run (KMeansHistory.frame I.encode ++ bits) =
            ((collectWith fW (Q.map codeG) (chunkRows M Q.length bits)).map finishW).getD []

/-- **`RandomizedMetricKMeansTarget` from the remaining machine statement.** If for each accuracy
there are accuracy data `A` and a number `K` of retries per query with `3 ≤ K * A.success` for
which `SamplerRun A K` holds, then the project's randomized target holds, with the polynomial
`coins = seedLengthP A K`. -/
theorem target_of_samplerRun
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (A : RandomAccuracy ε) (K : ℕ), 3 ≤ (K:ℝ) * A.success ∧ SamplerRun A K) :
    RandomizedMetricKMeansTarget := by
  intro ε hp
  obtain ⟨A, K, pay, run, B, hfin, hrun⟩ := h ε hp
  refine ⟨seedLengthP A K, run, B, hfin, fun I => ?_⟩
  obtain ⟨grids, codeG, codeF, code, rowsOf, passW, centersOf, fW, finishW, hplan, heasy,
    hfinish, hout⟩ := hrun I
  letI : MetricSpace (Fin I.n) := I.space
  letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
  have hL : (queryList I.d I.facilities A.depth).length * segLength A K I.encode.length ≤
      (seedLengthP A K).eval I.encode.length := by
    rw [seedLengthP_eval]; exact seedLength_ge A K I
  have key := seed_target_paths_of hp A K pay I grids codeG codeF code rowsOf passW centersOf fW
    (segLength A K I.encode.length) hplan heasy (segLength_ge A K I) finishW hfinish _ hL
  have hs : ∀ s : Fin ((seedLengthP A K).eval I.encode.length) → Bool,
      run (KMeansHistory.frame I.encode ++ List.ofFn s) =
        ((collectWith fW ((queryList I.d I.facilities A.depth).map codeG)
          (chunkRows (segLength A K I.encode.length) (queryList I.d I.facilities A.depth).length
            (List.ofFn s))).map finishW).getD [] :=
    fun s => hout _ (by rw [List.length_ofFn, seedLengthP_eval])
  simp only [hs]
  exact key

#print axioms frameWord_eq
#print axioms target_of_samplerRun

end Target


#print axioms pick_ticketTable
#print axioms fairWord_tape
#print axioms drawBlock_coded
#print axioms meteredBlock_tape
#print axioms meteredBlock_seed
#print axioms drawTickets_coded
#print axioms drawTickets_tape_bits
#print axioms block_law
#print axioms retry_law
#print axioms block_law_coded
#print axioms retry_law_coded
#print axioms retry_law_exact

end KMeansRuntime.Sampler
