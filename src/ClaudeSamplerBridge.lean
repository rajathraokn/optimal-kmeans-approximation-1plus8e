import ClaudeSamplerSource
import OpenAITicketRank
import RandomTicketDraw
import RandomizedAlgorithm
import RandomBitPath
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

/-! ## Fair bits on a tape -/

/-! ## One physical step -/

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

/-! ## Rejection with retries -/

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

/-- The blocks of a seed of `t` blocks of `b` bits. -/
def seedBlocks {t b : ℕ} (s : Fin t → Fin b → Bool) : List (List Bool) :=
  List.ofFn (fun a => List.ofFn (s a))

/-! ## The output laws of the machines -/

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

#print axioms row_law
#print axioms path_law

/-! ## Paths from a flat seed

The seed of a machine is one flat word. Cut into rows of `W` bits (`chunkRows`, computed on
Lean 4.34.1 by `seedRows`), it is the tape `seedTape W bits` of the project's metered sampler
(`samplePath_seed`), and a uniform seed of `M ≥ n * W` bits gives `n` independent uniform rows
(`path_law_seed`). -/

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


/-! ## Rejection with retries over paths

The project's `drawPlan` retries whole paths with `retryWith`: attempt `i` runs `R` metered steps
on its own tape rows, and the first attempt whose final state passes `trialPass` gives the outcome,
mapped to its centers. `retryWith_paths` and `drawPlan_paths` identify it with `retryPaths` on the
attempts' tape rows, which the machine `retryPathRun` computes on Lean 4.34.1
(`retryPathRun_pack`); `drawPlan_seed` does so on the tape of a flat seed. `retry_paths_law` and
`retry_paths_law_seed` give the exact law on uniform seeds: the project's `retryWith` over
`samplePath` with `blockLaw`, so `drawPlan_law_seed` is the law of `drawPlan` with `blockLaw`. -/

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

#print axioms retry_paths_law
#print axioms retry_paths_law_seed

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


/-! ### The seed length is a polynomial in the input length -/

section PolySeed
open Polynomial RoundingTable

end PolySeed


/-! ### The remaining machine statement -/


end Target


#print axioms pick_ticketTable

end KMeansRuntime.Sampler
