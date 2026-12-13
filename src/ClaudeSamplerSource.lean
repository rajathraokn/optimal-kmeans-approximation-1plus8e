/-!
# The fair-bit ticket sampler: toolchain-neutral definitions

Same-source file, checked with OpenAI's pinned Lean 4.34.1 and with the project's Lean 4.20.1.
It imports nothing beyond Lean's core library.

* `fairValue t` is the number read from a block `t` of fair bits, the first bit being the most
  significant one. This is the order of `KMeansHistory.fairWord`, which reads the high bit first
  and then the lower bits.
* `rank` copies `OAI.MetricKMedianRecovery.Dyadic.Canonical.rank` of OpenAI's
  `Sampling/SamplerContext.lean` (commit 231fff3d84657fd4e36282e32c099d048bbe6b68). The answer of
  OpenAI's `BinaryInverseCDF.find` is specified by it (`find_pack`).
* `pick rows v` is the outcome of the row selected by `rank` on the row weights, if any. With
  `rows = ticketTable l` it is `KMeansHistory.sampleBlock l v` (`sampleBlock_eq_rank`).
* `encodeOutcome` writes an optional outcome word: `none` is the empty word and `some o` is
  `true :: o`.
* `retryBlocks rows ts` is rejection with retries: one block per attempt, and an out-of-range block
  passes to the next block, as in `KMeansHistory.drawTickets`. `retryStep` is the per-block step
  (`retryBlocks_eq_foldl`).
* `rowStep a rows row` is one physical step of the project's metered sampler `meteredBlock` on a
  tape row: the first `bitLength` (total weight) bits of the row select the outcome word, and an
  out-of-range number gives the fallback word `a`. `pathWord rowsOf a w rs` performs one such step
  per tape row of `rs`, the table of round `t` at state word `v` being `rowsOf t v`, as the
  project's `samplePath` does with `meteredBlock`.
* `chunkRows W n bits` cuts a flat seed into `n` tape rows of `W` bits.
* `retryPaths rowsOf a w pass rss` is rejection with retries over paths, as the project's
  `retryWith` inside `drawPlan`: the final state word of the first attempt whose path passes the
  test `pass`. `attemptRows W R fuel bits` cuts a flat seed into `fuel` attempts of `R` rows of
  `W` bits.
* `collectWith f gs segs` answers the queries `gs` in order, query `g` reading its own seed
  segment through `f g`, and stops with `none` at the first query without an answer, as the
  project's `collectAnswers`.
* `frameWord` copies the project's prefix-free frame `KMeansHistory.frame` of `MetricInput.lean`.
  The randomized target runs its machine on `frame I.encode ++ List.ofFn s`
  (`ClaudeSamplerBridge.frameWord_eq`, `ClaudeSamplerMachine.frameWord_append`).

`ClaudeSamplerMachine` (Lean 4.34.1) proves that binary machines compute these functions on the
encoded ticket table; `ClaudeSamplerBridge` (Lean 4.20.1) identifies them with the project's sampler.
-/

namespace KMeansRuntime.Sampler

universe u

/-- The number read from a block of fair bits, first bit most significant. -/
def fairValue : List Bool → Nat
  | [] => 0
  | b :: bs => if b then 2 ^ bs.length + fairValue bs else fairValue bs

/-- OpenAI's `Dyadic.Canonical.rank`: the index of the first row whose cumulative weight
exceeds `v`, and `none` when `v` is at least the total weight. -/
def rank : List Nat → Nat → Option Nat
  | [], _ => none
  | w :: ws, v => if v < w then some 0 else (rank ws (v - w)).map Nat.succ

/-- The outcome of the row selected by `rank` on the row weights. -/
def pick {σ : Type u} (rows : List (Nat × σ)) (v : Nat) : Option σ :=
  (rank (rows.map Prod.fst) v).bind (fun j => (rows[j]?).map Prod.snd)

/-- The word of an optional outcome word. -/
def encodeOutcome : Option (List Bool) → List Bool
  | none => []
  | some o => true :: o

/-- Rejection with retries: the first block whose number selects a row decides the outcome. -/
def retryBlocks {σ : Type u} (rows : List (Nat × σ)) : List (List Bool) → Option σ
  | [] => none
  | t :: ts =>
    match pick rows (fairValue t) with
    | none => retryBlocks rows ts
    | some o => some o

/-- The per-block step of `retryBlocks`: an accepted outcome is kept, otherwise the next block is
read. -/
def retryStep {σ : Type u} (rows : List (Nat × σ)) (acc : Option σ) (t : List Bool) : Option σ :=
  match acc with
  | some o => some o
  | none => pick rows (fairValue t)

theorem retryStep_some_foldl {σ : Type u} (rows : List (Nat × σ)) (o : σ) :
    ∀ ts : List (List Bool), ts.foldl (retryStep rows) (some o) = some o
  | [] => rfl
  | _ :: ts => retryStep_some_foldl rows o ts

theorem retryBlocks_eq_foldl {σ : Type u} (rows : List (Nat × σ)) :
    ∀ ts : List (List Bool), retryBlocks rows ts = ts.foldl (retryStep rows) none
  | [] => rfl
  | t :: ts => by
    show retryBlocks rows (t :: ts) = ts.foldl (retryStep rows) (pick rows (fairValue t))
    cases h : pick rows (fairValue t) with
    | none =>
      show (match pick rows (fairValue t) with
        | none => retryBlocks rows ts
        | some o => some o) = _
      rw [h]
      exact retryBlocks_eq_foldl rows ts
    | some o =>
      show (match pick rows (fairValue t) with
        | none => retryBlocks rows ts
        | some o => some o) = _
      rw [h]
      exact (retryStep_some_foldl rows o ts).symm

/-! ## Physical steps on a tape of rows

`rowStep a rows row` is one physical step of the project's metered sampler `meteredBlock` on one
tape row: the first `bitLength` (total weight) bits of the row are read as a number, first bit
most significant, and select a row of the table `rows`; an out-of-range number gives the fallback
word `a`. `pathWord` performs one such step per tape row, the table of each round being given by
`rowsOf` from the round index and the current state word, as the project's `samplePath` does with
`meteredBlock`. -/

/-- The binary length of a number: `0` for `0`, otherwise `Nat.log2 n + 1`. It is the length of
Mathlib's `Nat.bits n`. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- One physical step on a tape row: the outcome word selected by the number of the first
`bitLength` (total weight) bits of the row, or the fallback word `a`. -/
def rowStep (a : List Bool) (rows : List (Nat × List Bool)) (row : List Bool) : List Bool :=
  (pick rows (fairValue (row.take (bitLength (rows.map Prod.fst).sum)))).getD a

/-- One physical step of a path on the pair (round, state word): the round advances and the
state word becomes the outcome of `rowStep` on the table of the round. -/
def pathStep (rowsOf : Nat → List Bool → List (Nat × List Bool)) (a : List Bool)
    (acc : Nat × List Bool) (row : List Bool) : Nat × List Bool :=
  (acc.1 + 1, rowStep a (rowsOf acc.1 acc.2) row)

/-- The state word after one physical step per tape row, from the state word `w` at round `0`. -/
def pathWord (rowsOf : Nat → List Bool → List (Nat × List Bool)) (a w : List Bool)
    (rs : List (List Bool)) : List Bool :=
  (rs.foldl (pathStep rowsOf a) (0, w)).2

theorem pathStep_foldl_fst (rowsOf : Nat → List Bool → List (Nat × List Bool)) (a : List Bool) :
    ∀ (rs : List (List Bool)) (acc : Nat × List Bool),
      (rs.foldl (pathStep rowsOf a) acc).1 = acc.1 + rs.length
  | [], _ => rfl
  | r :: rs, acc => by
    show (rs.foldl (pathStep rowsOf a) (pathStep rowsOf a acc r)).1 = acc.1 + (rs.length + 1)
    rw [pathStep_foldl_fst rowsOf a rs]
    show acc.1 + 1 + rs.length = acc.1 + (rs.length + 1)
    omega

/-- The round counter after `rs` is the number of rows read, and the state word is `pathWord`. -/
theorem pathStep_foldl (rowsOf : Nat → List Bool → List (Nat × List Bool)) (a w : List Bool)
    (rs : List (List Bool)) :
    rs.foldl (pathStep rowsOf a) (0, w) = (rs.length, pathWord rowsOf a w rs) := by
  have h := pathStep_foldl_fst rowsOf a rs (0, w)
  refine Prod.ext ?_ rfl
  show (rs.foldl (pathStep rowsOf a) (0, w)).1 = rs.length
  rw [h]
  exact Nat.zero_add _

/-- The last physical step of a path uses the table of round `rs.length`. -/
theorem pathWord_concat (rowsOf : Nat → List Bool → List (Nat × List Bool)) (a w : List Bool)
    (rs : List (List Bool)) (r : List Bool) :
    pathWord rowsOf a w (rs ++ [r]) = rowStep a (rowsOf rs.length (pathWord rowsOf a w rs)) r := by
  show ((rs ++ [r]).foldl (pathStep rowsOf a) (0, w)).2 = _
  rw [List.foldl_append, pathStep_foldl]
  rfl

theorem pathWord_nil (rowsOf : Nat → List Bool → List (Nat × List Bool)) (a w : List Bool) :
    pathWord rowsOf a w [] = w := rfl

/-- The tape rows of a flat seed: `n` rows of `W` consecutive bits each. -/
def chunkRows (W n : Nat) (bits : List Bool) : List (List Bool) :=
  List.ofFn (fun i : Fin n => (bits.drop (W * i.val)).take W)

/-- Rejection with retries over paths, as the project's `retryWith` inside `drawPlan`: the attempts
read disjoint groups of tape rows, and the final state word of the first attempt that passes the
test `pass` is the outcome. -/
def retryPaths (rowsOf : Nat → List Bool → List (Nat × List Bool)) (a w : List Bool)
    (pass : List Bool → Bool) : List (List (List Bool)) → Option (List Bool)
  | [] => none
  | rs :: rss =>
    if pass (pathWord rowsOf a w rs) = true then some (pathWord rowsOf a w rs)
    else retryPaths rowsOf a w pass rss

/-- The attempts of a flat seed: `fuel` consecutive groups of `R` tape rows of `W` bits. -/
def attemptRows (W R fuel : Nat) (bits : List Bool) : List (List (List Bool)) :=
  (chunkRows (R * W) fuel bits).map (chunkRows W R)

/-! ## Answers to a list of queries -/

/-- Collection of the answers to a list of queries, as the project's `collectAnswers`: query `g`
reads its own seed segment through `f g`, and the first query without an answer, or without a
segment, stops the collection with `none`. -/
def collectWith {G A : Type u} (f : G → List Bool → Option A) :
    List G → List (List Bool) → Option (List (G × A))
  | [], _ => some []
  | _ :: _, [] => none
  | g :: gs, s :: ss =>
    match f g s with
    | none => none
    | some x => (collectWith f gs ss).map (fun xs => (g, x) :: xs)

/-! ## The framed instance word -/

/-- The project's prefix-free frame `KMeansHistory.frame`: every data bit is preceded by `true`,
and `false` ends the block. -/
def frameWord : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frameWord bs

#print axioms pathStep_foldl
#print axioms pathWord_concat

#print axioms retryStep_some_foldl
#print axioms retryBlocks_eq_foldl

end KMeansRuntime.Sampler
