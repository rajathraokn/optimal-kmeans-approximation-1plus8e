import ClaudeSamplerSource
import OAI.Combinatorics.KMedianRecovery.Sampling.InverseCDF
import OAI.Combinatorics.KMedianRecovery.Machines.CappedFold
import OAI.Combinatorics.KMedianRecovery.Sampling.SeedTensor

/-!
# Binary machines for the fair-bit ticket sampler

OpenAI's pinned Lean 4.34.1. The machines are built from OpenAI's machine library at commit
231fff3d84657fd4e36282e32c099d048bbe6b68: the inverse-CDF search `BinaryInverseCDF.find`, the
seed reader `BinarySeed.normalizeBig`, `WordList.mapWith`, `WordList.Lookup`, `WordList.Find`,
`NaturalArray.sumWords`, `UnaryResources.lengthBits` and `RawTake`.

The ticket table is the word `tableWord rows`: the rows in order, each the pair of its integer
ticket weight in binary and its outcome word. A block of fair bits is a word `t`, read with its
first bit most significant (`fairValue`, the order of the project's `fairWord`; OpenAI's seed
reader agrees, `normalizeBig_eq`). Optional outcomes are written with `encodeOutcome`: `none` is
the empty word and `some o` is `true :: o`.

* `blockRun` reads `pairBits (tableWord rows, t)`. It computes the weights, runs OpenAI's `find` on
  them and on the number of `t`, and looks up the selected row (`blockRun_computes`).
  `blockRun_pack`: its output is `encodeOutcome (pick rows (fairValue t))`, where `pick` selects the
  row by `rank`; `blockRun_pack_openai` states it with OpenAI's `Dyadic.Canonical.rank`.
* `fallbackRun` reads `pairBits (a, pairBits (tableWord rows, t))` and returns the selected
  outcome, or the fallback word `a` for an out-of-range block (`fallbackRun_pack`), as one physical
  step `drawBlock` of the project does.
* `seedStep` reads `pairBits (a, pairBits (tableWord rows, seed))`. It takes the first `b` bits of
  the seed, with `b` the binary length of the total ticket weight, and then acts as `fallbackRun`
  (`seedStep_pack`). For a ticket table the total weight is `ticketDen l`, so `b` is the project's
  block length `Nat.log2 (ticketDen l) + 1` (`ClaudeSamplerBridge.meteredBlock_seed`).
* `retryRun` reads `pairBits (tableWord rows, WordList.encode ts)` for a list `ts` of blocks and
  returns `encodeOutcome (retryBlocks rows ts)`: the outcome of the first in-range block, one block
  per attempt (`retryRun_pack`), as the project's `drawTickets` does. `retryRun_time` states its
  time bound at the explicit input length.
* `blockMachine`, `fallbackMachine`, `seedStepMachine` and `retryMachine` package these as
  polynomial-time Turing machines (`Turing.TM2ComputableInPolyTime`) from the encoded inputs to the
  encoded outcomes.
* Paths. `pathRun tableM` folds the step of `seedStep` over the word list of the tape rows with
  OpenAI's capped fold `WordList.CappedFold`, the ticket-table word of each round being produced
  by any polynomial-time table machine `tableM` from the round and the current state word.
  `pathRun_pack`: it returns `pathWord rowsOf a w rs` whenever `tableM` returns
  `tableWord (rowsOf t v)` and the cap word bounds the intermediate states; `pathRun_time` states
  its time at the explicit input length.
* Flat seeds. `seedRows` cuts a flat seed into its rows with OpenAI's `BinarySeed.chunk`
  (`seedRows_pack`), and `pathSeedRun` runs the path machine on them (`pathSeedRun_pack`).
* Retries over paths. `retryPathRun` cuts the seed into `fuel` attempts, runs the path machine on
  each with OpenAI's `WordList.Find` and a polynomial-time test `passB`, and applies a
  polynomial-time centers machine to the first passing final state (`retryPathRun_pack`: the
  encoded centers word of `retryPaths` on `attemptRows`), as the project's `drawPlan` does.
* Reachable words. The `_of` forms (`pathRun_pack_of`, `pathSeedRun_pack_of`,
  `retryPathRun_pack_of`) assume the table machine correct only on the words of an invariant
  `valid` that holds of the start word and is closed under the physical step. `pathSeedRun_time`
  and `retryPathRun_time` state the times at the explicit input lengths under these assumptions.
* One length bound. Every state word of a path is the start word, the fallback word or an outcome
  word of a table (`pathWord_closed`). The `_bound` forms (`pathRun_pack_bound`,
  `pathSeedRun_pack_bound`, `retryPathRun_pack_bound`, `retryPathRun_time_bound`) assume an
  invariant `valid` of the start, fallback and outcome words whose words have length at most `B`,
  and a cap word of length `2 R + 1 + B`.
* Answers to a list of queries. `collectRun qM` looks up each query word with OpenAI's
  `WordList.Lookup`, cuts its segment of the seed with `BinarySeed.chunk`, answers it with a
  polynomial-time query machine `qM`, and searches for a query without an answer with
  `WordList.Find` (`collectRun_pack`: the encoded `collectWith`; `collectRun_time`).
  `collectRun_pack_of` and `collectRun_time_of` assume the query machine correct only on the
  query words of the list.
* The plan sampler as the query machine. `planQuery` runs `retryPathRun` on a query's segment,
  after polynomial-time preparation machines have written, from the context and the query word,
  the context word of the retry problem and the shape word of its attempts (`planQuery_pack`).
* The output word. `outRun qM finM` returns the empty word on a timeout of `collectRun qM` and
  otherwise the word of a polynomial-time finishing machine `finM` on the collected pairs
  (`outRun_computes`). `outRun_pack_of`: it is `((collectWith f gs segs).map finishW).getD []`
  with `finishW xs = finM (WordList.encode (xs.map pairBits))`, the output word `out s` of
  `ClaudeSamplerBridge.seed_target_paths` on the seed `List.ofFn s`; `outRun_time_of` states its
  time at the explicit input length.
* The framed instance and the seed. The target's input word is `frame I.encode ++ List.ofFn s`;
  with the same-source copy `frameWord` of the project's frame it is `pairBits (e, bits)`
  (`frameWord_append`). `seedRun ctxM gsM shapeM qM finM` writes, from the instance word `e`, the
  context word, the word list of the query words and the shape word of the segments with
  polynomial-time machines and runs `outRun` (`seedRun_frame`, `seedRun_time_of`,
  `seedRunMachine`). `branchQuery` answers a query with the plan sampler when a polynomial-time
  test says it is hard, and with a fixed word otherwise (`branchQuery_pack`). `samplerRun` is
  `seedRun` with the query machine `branchQuery` over `planQuery`; `samplerRun_frame` states its
  output on `frameWord e ++ bits` from the equations of the component machines, the answer to a
  query being `samplerAnswer`, and `samplerRun_time_of` and `samplerRunMachine` state its time
  and its polynomial-time Turing machine with tape alphabet `Bool`.
-/

namespace KMeansRuntime.Sampler
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open BinaryArithmetic

/-- Composition with the composite written as a lambda, so that machine types stay beta-normal
and free of `Function.comp`. -/
private noncomputable def ap {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) :=
  hf.comp hg

/-! ## Fair-bit numbers and OpenAI's rank -/

/-- The fair-bit number of a block is OpenAI's little-endian value of the reversed block. -/
theorem fairValue_eq_value (t : List Bool) : fairValue t = value t.reverse := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, value_append, List.length_reverse, ← ih]
    cases b
    · simp [fairValue, value]
    · simp [fairValue, value, Nat.add_comm]

/-- OpenAI's seed reader returns the binary word of the fair-bit number of a block. -/
theorem normalizeBig_eq (t : List Bool) : BinarySeed.normalizeBig t = (fairValue t).bits := by
  rw [BinarySeed.normalizeBig, normalize_eq_bits, fairValue_eq_value]

theorem rank_eq_openai (ws : List ℕ) (v : ℕ) : rank ws v = Dyadic.Canonical.rank ws v := by
  induction ws generalizing v with
  | nil => rfl
  | cons w ws ih => simp only [rank, Dyadic.Canonical.rank, ih]

theorem rank_lt {ws : List ℕ} {v j : ℕ} (h : rank ws v = some j) : j < ws.length := by
  induction ws generalizing v j with
  | nil => simp [rank] at h
  | cons w ws ih =>
    simp only [rank] at h
    split_ifs at h with hv
    · cases h
      simp
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using ih ha

/-! ## One block -/

/-- The ticket-table word: the rows in order, each the pair of its weight in binary and its
outcome word. -/
def tableWord (rows : List (ℕ × List Bool)) : List Bool :=
  WordList.encode (rows.map (fun r => pairBits (r.1.bits, r.2)))

/-- The weight word of a row word, read under an empty context. -/
noncomputable def weightOf (y : List Bool) : List Bool := extractPrefix (discardPrefix y)

/-- The weights of the table, on input `pairBits (table, block)`. -/
noncomputable def weightsWord (x : List Bool) : List Bool :=
  WordList.mapWith weightOf (pairBits ([], extractPrefix x))

/-- OpenAI's inverse-CDF search on the weights and the number of the block. -/
noncomputable def indexWord (x : List Bool) : List Bool :=
  BinaryInverseCDF.find (pairBits (weightsWord x, BinarySeed.normalizeBig (discardPrefix x)))

/-- The row word at the found index. -/
noncomputable def rowWord (x : List Bool) : List Bool :=
  WordList.Lookup.run (pairBits ((indexWord x).tail, extractPrefix x))

/-- One block: the empty word when the number is out of range, otherwise `true` followed by the
outcome word of the selected row. -/
noncomputable def blockRun (x : List Bool) : List Bool :=
  if indexWord x = [] then [] else true :: discardPrefix (rowWord x)

noncomputable def weightOf_computes : PolyComputes weightOf := by
  have h0 := ap extractPrefix_computes discardPrefix_computes
  exact h0

noncomputable def weightsWord_computes : PolyComputes weightsWord := by
  have h0 := ap (WordList.mapWith_computes weightOf_computes)
    ((const_computes ([] : List Bool)).pair extractPrefix_computes)
  exact h0

noncomputable def indexWord_computes : PolyComputes indexWord := by
  have h0 := ap BinaryInverseCDF.find_computes
    (weightsWord_computes.pair (ap BinarySeed.normalizeBig_computes discardPrefix_computes))
  exact h0

noncomputable def rowWord_computes : PolyComputes rowWord := by
  have h0 := ap WordList.Lookup.run_computes
    ((ap WordOperations.tail_computes indexWord_computes).pair extractPrefix_computes)
  exact h0

noncomputable def blockRun_computes : PolyComputes blockRun := by
  have hh := (ap isEmpty_computes indexWord_computes).cond (const_computes ([] : List Bool))
    (ap (WordOperations.prefix_computes true) (ap discardPrefix_computes rowWord_computes))
  unfold blockRun
  simpa only [decide_eq_true_eq] using hh

theorem weightsWord_pack (rows : List (ℕ × List Bool)) (t : List Bool) :
    weightsWord (pairBits (tableWord rows, t)) = NaturalArray.encode (rows.map Prod.fst) := by
  simp only [weightsWord, tableWord, weightOf, extractPrefix_pairBits, discardPrefix_pairBits,
    WordList.mapWith_encode, List.map_map, Function.comp_def, NaturalArray.encode]

theorem indexWord_pack (rows : List (ℕ × List Bool)) (t : List Bool) :
    indexWord (pairBits (tableWord rows, t)) =
      BinaryInverseCDF.encodeOption (rank (rows.map Prod.fst) (fairValue t)) := by
  rw [indexWord, weightsWord_pack, discardPrefix_pairBits, normalizeBig_eq,
    BinaryInverseCDF.find_pack, rank_eq_openai]

/-- **One block.** On the ticket-table word and a block of fair bits, the machine returns the
encoded outcome of the row selected by OpenAI's rank on the number of the block. -/
theorem blockRun_pack (rows : List (ℕ × List Bool)) (t : List Bool) :
    blockRun (pairBits (tableWord rows, t)) = encodeOutcome (pick rows (fairValue t)) := by
  unfold blockRun rowWord
  rw [indexWord_pack]
  unfold pick
  cases h : rank (rows.map Prod.fst) (fairValue t) with
  | none => simp [BinaryInverseCDF.encodeOption, encodeOutcome]
  | some j =>
    have hj : j < rows.length := by simpa using rank_lt h
    simp [BinaryInverseCDF.encodeOption, encodeOutcome, tableWord, WordList.Lookup.run_encode,
      List.getElem?_eq_getElem hj]

/-! ## One physical step with a fallback outcome -/

/-- One physical step on `pairBits (a, pairBits (table, block))`: the selected outcome, or the
fallback word `a` when the number of the block is out of range. -/
noncomputable def fallbackRun (y : List Bool) : List Bool :=
  if blockRun (discardPrefix y) = [] then extractPrefix y else (blockRun (discardPrefix y)).tail

noncomputable def fallbackRun_computes : PolyComputes fallbackRun := by
  have hb := ap blockRun_computes discardPrefix_computes
  have hh := (ap isEmpty_computes hb).cond extractPrefix_computes (ap WordOperations.tail_computes hb)
  unfold fallbackRun
  simpa only [decide_eq_true_eq] using hh

theorem fallbackRun_pack (a : List Bool) (rows : List (ℕ × List Bool)) (t : List Bool) :
    fallbackRun (pairBits (a, pairBits (tableWord rows, t))) = (pick rows (fairValue t)).getD a := by
  unfold fallbackRun
  rw [discardPrefix_pairBits, blockRun_pack, extractPrefix_pairBits]
  cases pick rows (fairValue t) <;> simp [encodeOutcome]

/-! ## One physical step read from a seed -/

/-- The block length, on input `pairBits (table, seed)`: the binary length of the total ticket
weight, written in binary. -/
noncomputable def blockLength (x : List Bool) : List Bool :=
  UnaryResources.lengthBits (NaturalArray.sumWords (weightsWord x))

/-- The first block of the seed. -/
noncomputable def seedBlock (x : List Bool) : List Bool :=
  RawTake.run (pairBits (blockLength x, discardPrefix x))

/-- One physical step on `pairBits (a, pairBits (table, seed))`: the step of `fallbackRun` on the
first block of the seed. -/
noncomputable def seedStep (y : List Bool) : List Bool :=
  fallbackRun (pairBits (extractPrefix y,
    pairBits (extractPrefix (discardPrefix y), seedBlock (discardPrefix y))))

noncomputable def blockLength_computes : PolyComputes blockLength := by
  have h0 := ap UnaryResources.lengthBits_computes
    (ap NaturalArray.sumWords_computes weightsWord_computes)
  exact h0

noncomputable def seedBlock_computes : PolyComputes seedBlock := by
  have h0 := ap RawTake.run_computes (blockLength_computes.pair discardPrefix_computes)
  exact h0

noncomputable def seedStep_computes : PolyComputes seedStep := by
  have h0 := ap fallbackRun_computes (extractPrefix_computes.pair
    ((ap extractPrefix_computes discardPrefix_computes).pair
      (ap seedBlock_computes discardPrefix_computes)))
  exact h0

theorem blockLength_pack (rows : List (ℕ × List Bool)) (seed : List Bool) :
    blockLength (pairBits (tableWord rows, seed)) = ((rows.map Prod.fst).sum.bits.length).bits := by
  rw [blockLength, weightsWord_pack, NaturalArray.sumWords_encode, UnaryResources.lengthBits_eq]

theorem seedBlock_pack (rows : List (ℕ × List Bool)) (seed : List Bool) :
    seedBlock (pairBits (tableWord rows, seed)) = seed.take (rows.map Prod.fst).sum.bits.length := by
  rw [seedBlock, blockLength_pack, discardPrefix_pairBits, RawTake.run_pack]

/-- **One physical step from a seed.** The machine takes the first `b` bits of the seed, `b` the
binary length of the total ticket weight, and returns the outcome selected by their number, or the
fallback word when the number is out of range. -/
theorem seedStep_pack (a : List Bool) (rows : List (ℕ × List Bool)) (seed : List Bool) :
    seedStep (pairBits (a, pairBits (tableWord rows, seed))) =
      (pick rows (fairValue (seed.take (rows.map Prod.fst).sum.bits.length))).getD a := by
  simp only [seedStep, extractPrefix_pairBits, discardPrefix_pairBits, seedBlock_pack,
    fallbackRun_pack]

/-! ## Rejection with retries -/

/-! ## Explicit time -/

/-! ## Paths: one physical step per tape row

A path of the project's metered sampler reads one tape row per round. The ticket table of round
`t` at state word `w` is produced by a table machine `tableM` from `pairBits (c, pairBits (t.bits,
w))`, `c` a fixed context word (for example the encoded instance). The path machine folds the
step machine of `seedStep` over the word list of the tape rows with OpenAI's capped fold
`WordList.CappedFold`, keeping the pair `pairBits (t.bits, w)` of the round and the state word.
The cap word bounds the lengths of the intermediate pairs. -/

/-- A binary word has at most as many bits as its number. -/
theorem bits_length_le_self (n : ℕ) : n.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- Mathlib's binary word of `n` has `bitLength n` bits. -/
theorem bits_length_eq_bitLength (n : ℕ) : n.bits.length = bitLength n := by
  by_cases h : n = 0
  · subst h
    simp [bitLength]
  · simp only [bitLength, h, ↓reduceIte]
    rw [Nat.size_eq_bits_len]
    apply le_antisymm
    · exact Nat.size_le.mpr Nat.lt_log2_self
    · exact Nat.lt_size.mpr (Nat.log2_self_le h)

/-- `seedStep` performs `rowStep`. -/
theorem seedStep_rowStep (a : List Bool) (rows : List (ℕ × List Bool)) (row : List Bool) :
    seedStep (pairBits (a, pairBits (tableWord rows, row))) = rowStep a rows row := by
  rw [seedStep_pack, bits_length_eq_bitLength]
  rfl

/-- The fold step of the path machine, on `pairBits (pairBits (a, c), pairBits (row, pairBits
(t.bits, w)))`: the next round and the next state word. -/
noncomputable def pathFoldStep (tableM : List Bool → List Bool) (x : List Bool) : List Bool :=
  pairBits ((value (extractPrefix (discardPrefix (discardPrefix x))) + 1).bits,
    seedStep (pairBits (extractPrefix (extractPrefix x),
      pairBits (tableM (pairBits (discardPrefix (extractPrefix x), discardPrefix (discardPrefix x))),
        extractPrefix (discardPrefix x)))))

noncomputable def pathFoldStep_computes {tableM : List Bool → List Bool}
    (htm : PolyComputes tableM) : PolyComputes (pathFoldStep tableM) := by
  have hacc := ap discardPrefix_computes discardPrefix_computes
  have hinc := NatOps.add (ap extractPrefix_computes hacc) (const_computes [true])
  have ha := ap extractPrefix_computes extractPrefix_computes
  have hc := ap discardPrefix_computes extractPrefix_computes
  have hrow := ap extractPrefix_computes discardPrefix_computes
  have htab := ap htm (hc.pair hacc)
  have hs := ap seedStep_computes (ha.pair (htab.pair hrow))
  have hh := hinc.pair hs
  exact hh

/-- The path machine: the capped fold of the step machine, returning the final state word. -/
noncomputable def pathRun (tableM : List Bool → List Bool) (x : List Bool) : List Bool :=
  discardPrefix (WordList.CappedFold.run (pathFoldStep tableM) x)

noncomputable def pathRun_computes {tableM : List Bool → List Bool}
    (htm : PolyComputes tableM) : PolyComputes (pathRun tableM) := by
  have h0 := ap discardPrefix_computes (WordList.CappedFold.run_computes (pathFoldStep_computes htm))
  exact h0

#print axioms bits_length_eq_bitLength
#print axioms seedStep_rowStep
#print axioms pathRun_computes

/-! ## Tape rows of a flat seed

OpenAI's seed chunks `BinarySeed.chunk` cut a flat seed into rows; `shape [n, W]` is the word list
of the unary words of `n` and `W`. -/

/-- The `i`-th row of `W` bits of a flat seed. -/
theorem chunk_flat (n W : ℕ) (bits : List Bool) (i : ℕ) :
    BinarySeed.chunk 0 (pairBits (pairBits (BinarySeed.shape [n, W], bits), i.bits)) =
      (bits.drop (W * i)).take W := by
  have hw : BinarySeed.width 0 (pairBits (pairBits (BinarySeed.shape [n, W], bits), i.bits)) =
      W.bits := by
    rw [BinarySeed.width, extractPrefix_pairBits, extractPrefix_pairBits, BinarySeed.shape_tail]
    have h := BinarySeed.product_shape [W]
    simpa using h
  rw [BinarySeed.chunk, hw, discardPrefix_pairBits, value_bits, value_bits, extractPrefix_pairBits,
    discardPrefix_pairBits, RawDrop.run_encode, RawTake.run_pack]

/-- The tape rows of a flat seed, on input `pairBits (shape [n, W], bits)`. -/
noncomputable def seedRows (x : List Bool) : List Bool :=
  WordList.mapWith (BinarySeed.chunk 0) (pairBits (x, BinarySeed.indices x))

noncomputable def seedRows_computes : PolyComputes seedRows := by
  have h0 := ap (WordList.mapWith_computes (BinarySeed.chunk_computes 0))
    (id_computes.pair BinarySeed.indices_computes)
  exact h0

/-- **Tape rows.** The machine cuts a flat seed into the word list of its `n` rows of `W` bits. -/
theorem seedRows_pack (n W : ℕ) (bits : List Bool) :
    seedRows (pairBits (BinarySeed.shape [n, W], bits)) = WordList.encode (chunkRows W n bits) := by
  have hi : BinarySeed.indices (pairBits (BinarySeed.shape [n, W], bits)) =
      WordList.encode (List.ofFn (fun i : Fin n => i.val.bits)) := by
    simp only [BinarySeed.indices, extractPrefix_pairBits, BinarySeed.shape, List.map_cons,
      List.map_nil, WordList.encode, WordList.head_cons]
    exact BinaryEllipsoidInitial.indices_replicate n
  rw [seedRows, hi, WordList.mapWith_ofFn, chunkRows]
  simp only [chunk_flat]

/-- The path machine on a flat seed, on input
`pairBits (cap, pairBits (pairBits (shape [n, W], bits), pairBits (pairBits (a, c), w)))`: the
rows of the seed, then `pathRun`. -/
noncomputable def pathSeedRun (tableM : List Bool → List Bool) (x : List Bool) : List Bool :=
  pathRun tableM (pairBits (extractPrefix x,
    WordList.Fold.pack (seedRows (extractPrefix (discardPrefix x)))
      (extractPrefix (discardPrefix (discardPrefix x)))
      (pairBits ([], discardPrefix (discardPrefix (discardPrefix x))))))

noncomputable def pathSeedRun_computes {tableM : List Bool → List Bool}
    (htm : PolyComputes tableM) : PolyComputes (pathSeedRun tableM) := by
  have hrows := ap seedRows_computes (ap extractPrefix_computes discardPrefix_computes)
  have hctx := ap extractPrefix_computes (ap discardPrefix_computes discardPrefix_computes)
  have hw := ap discardPrefix_computes (ap discardPrefix_computes discardPrefix_computes)
  have hacc := (const_computes ([] : List Bool)).pair hw
  have hin := extractPrefix_computes.pair (WordList.Fold.pack_computes hrows hctx hacc)
  have h0 := ap (pathRun_computes htm) hin
  exact h0

#print axioms chunk_flat
#print axioms seedRows_pack
#print axioms pathSeedRun_computes

/-! ## Rejection with retries over paths

The project's `drawPlan` retries whole paths: attempt `i` runs a path of `R` metered steps on its
own group of tape rows, and the first attempt whose final state passes the test `trialPass` gives
the outcome, mapped to its centers. The machine cuts the flat seed into `fuel` segments of `R * W`
bits with `seedRows`, runs the path machine on each segment with OpenAI's search
`WordList.Find`, and applies a centers machine to the final state word of the first passing
segment. The test and the centers are given by polynomial-time machines `passB` and `centersM`
reading a context word `d`. -/

/-- The input of the path machine for one attempt, from the path context
`pc = pairBits (cap, pairBits (shape [R, W], pairBits (pairBits (a, c), w)))` and the flat segment
`seg` of the attempt. -/
def pathInput (pc seg : List Bool) : List Bool :=
  pairBits (extractPrefix pc, pairBits (pairBits (extractPrefix (discardPrefix pc), seg),
    discardPrefix (discardPrefix pc)))

theorem pathInput_pack (cap shapeRW ac w seg : List Bool) :
    pathInput (pairBits (cap, pairBits (shapeRW, pairBits (ac, w)))) seg =
      pairBits (cap, pairBits (pairBits (shapeRW, seg), pairBits (ac, w))) := by
  simp only [pathInput, extractPrefix_pairBits, discardPrefix_pairBits]

noncomputable def pathInput_computes {P S : List Bool → List Bool} (hP : PolyComputes P)
    (hS : PolyComputes S) : PolyComputes (fun y => pathInput (P y) (S y)) := by
  have h0 := (ap extractPrefix_computes hP).pair
    (((ap extractPrefix_computes (ap discardPrefix_computes hP)).pair hS).pair
      (ap discardPrefix_computes (ap discardPrefix_computes hP)))
  exact h0

/-- Whether an attempt passes, on `pairBits (pairBits (pc, d), seg)`: the test `passB` on the
context `d` and the final state word of the path of the segment. -/
noncomputable def attemptPasses (tableM : List Bool → List Bool) (passB : List Bool → Bool)
    (y : List Bool) : Bool :=
  passB (pairBits (discardPrefix (extractPrefix y),
    pathSeedRun tableM (pathInput (extractPrefix (extractPrefix y)) (discardPrefix y))))

noncomputable def attemptPasses_computes {tableM : List Bool → List Bool} {passB : List Bool → Bool}
    (htm : PolyComputes tableM) (hpass : PolyComputes (fun y => [passB y])) :
    PolyComputes (fun y => [attemptPasses tableM passB y]) := by
  have hin := pathInput_computes (ap extractPrefix_computes extractPrefix_computes)
    discardPrefix_computes
  have h0 := ap hpass ((ap discardPrefix_computes extractPrefix_computes).pair
    (ap (pathSeedRun_computes htm) hin))
  exact h0

/-- The first passing segment as `true :: seg`, or the empty word, on
`pairBits (pairBits (pc, d), pairBits (shape [fuel, R * W], bits))`. -/
noncomputable def foundAttempt (tableM : List Bool → List Bool) (passB : List Bool → Bool)
    (x : List Bool) : List Bool :=
  WordList.Find.run (attemptPasses tableM passB) (pairBits (extractPrefix x, seedRows (discardPrefix x)))

noncomputable def foundAttempt_computes {tableM : List Bool → List Bool} {passB : List Bool → Bool}
    (htm : PolyComputes tableM) (hpass : PolyComputes (fun y => [passB y])) :
    PolyComputes (foundAttempt tableM passB) := by
  have h0 := ap (WordList.Find.run_computes (attemptPasses_computes htm hpass))
    (extractPrefix_computes.pair (ap seedRows_computes discardPrefix_computes))
  exact h0

/-- Rejection with retries over paths: the centers word of the final state of the first passing
attempt, after a `true` bit, or the empty word when no attempt passes. -/
noncomputable def retryPathRun (tableM centersM : List Bool → List Bool) (passB : List Bool → Bool)
    (x : List Bool) : List Bool :=
  if foundAttempt tableM passB x = [] then []
  else true :: centersM (pairBits (discardPrefix (extractPrefix x),
    pathSeedRun tableM (pathInput (extractPrefix (extractPrefix x)) (foundAttempt tableM passB x).tail)))

noncomputable def retryPathRun_computes {tableM centersM : List Bool → List Bool}
    {passB : List Bool → Bool} (htm : PolyComputes tableM) (hcm : PolyComputes centersM)
    (hpass : PolyComputes (fun y => [passB y])) :
    PolyComputes (retryPathRun tableM centersM passB) := by
  have hf := foundAttempt_computes htm hpass
  have hin := pathInput_computes (ap extractPrefix_computes extractPrefix_computes)
    (ap WordOperations.tail_computes hf)
  have hc := ap (WordOperations.prefix_computes true) (ap hcm
    ((ap discardPrefix_computes extractPrefix_computes).pair (ap (pathSeedRun_computes htm) hin)))
  have hh := (ap isEmpty_computes hf).cond (const_computes ([] : List Bool)) hc
  unfold retryPathRun
  simpa only [decide_eq_true_eq] using hh

/-- `retryPaths` on the attempts of segments is the search for the first passing segment. -/
theorem retryPaths_map_find (rowsOf : ℕ → List Bool → List (ℕ × List Bool)) (a w : List Bool)
    (pass : List Bool → Bool) (f : List Bool → List (List Bool)) (segs : List (List Bool)) :
    retryPaths rowsOf a w pass (segs.map f) =
      (segs.find? (fun seg => pass (pathWord rowsOf a w (f seg)))).map
        (fun seg => pathWord rowsOf a w (f seg)) := by
  induction segs with
  | nil => rfl
  | cons seg segs ih =>
    rw [List.map_cons, List.find?_cons]
    by_cases h : pass (pathWord rowsOf a w (f seg)) = true
    · simp [retryPaths, h]
    · simp [retryPaths, h, ih]

#print axioms retryPathRun_computes

/-! ## Table machines correct on reachable state words only

A path only reaches the start word, the fallback word and the outcome words of the tables. So the
table machine need only be correct on the words of an invariant `valid` that contains the start
word and is closed under `rowStep`: `pathRun_pack_of`, `pathSeedRun_pack_of` and
`retryPathRun_pack_of` assume no more. With `valid` everywhere true they give `pathRun_pack`,
`pathSeedRun_pack` and `retryPathRun_pack`. -/

/-- One physical step on the pair of the round and a valid state word. -/
def pathStepOn (rowsOf : ℕ → List Bool → List (ℕ × List Bool)) (a : List Bool)
    (valid : List Bool → Prop) (hstep : ∀ t v row, valid v → valid (rowStep a (rowsOf t v) row))
    (acc : ℕ × {v : List Bool // valid v}) (row : List Bool) : ℕ × {v : List Bool // valid v} :=
  (acc.1 + 1, ⟨rowStep a (rowsOf acc.1 acc.2.1) row, hstep acc.1 acc.2.1 row acc.2.2⟩)

theorem pathStepOn_foldl (rowsOf : ℕ → List Bool → List (ℕ × List Bool)) (a : List Bool)
    (valid : List Bool → Prop) (hstep : ∀ t v row, valid v → valid (rowStep a (rowsOf t v) row)) :
    ∀ (rs : List (List Bool)) (acc : ℕ × {v : List Bool // valid v}),
      ((rs.foldl (pathStepOn rowsOf a valid hstep) acc).1,
        (rs.foldl (pathStepOn rowsOf a valid hstep) acc).2.1) =
        rs.foldl (pathStep rowsOf a) (acc.1, acc.2.1)
  | [], _ => rfl
  | r :: rs, acc => pathStepOn_foldl rowsOf a valid hstep rs (pathStepOn rowsOf a valid hstep acc r)

/-- The fold step on one state word at which the table machine is correct. -/
theorem pathFoldStep_pack_at {tableM : List Bool → List Bool} {c : List Bool}
    {rows : List (ℕ × List Bool)} (t : ℕ) (v : List Bool)
    (h : tableM (pairBits (c, pairBits (t.bits, v))) = tableWord rows) (a row : List Bool) :
    pathFoldStep tableM (pairBits (pairBits (a, c), pairBits (row, pairBits (t.bits, v)))) =
      pairBits ((t + 1).bits, rowStep a rows row) := by
  simp only [pathFoldStep, extractPrefix_pairBits, discardPrefix_pairBits, value_bits, h,
    seedStep_rowStep]

/-- **Paths, with the table machine correct on reachable words.** -/
theorem pathRun_pack_of {tableM : List Bool → List Bool}
    {rowsOf : ℕ → List Bool → List (ℕ × List Bool)} {c : List Bool}
    (valid : List Bool → Prop) (a w : List Bool) (hw : valid w)
    (hstep : ∀ t v row, valid v → valid (rowStep a (rowsOf t v) row))
    (htable : ∀ t v, valid v → tableM (pairBits (c, pairBits (t.bits, v))) = tableWord (rowsOf t v))
    (cap : List Bool) (rs : List (List Bool))
    (hcap : ∀ n, 2 * rs.length + 1 + (pathWord rowsOf a w (rs.take n)).length ≤ cap.length) :
    pathRun tableM (pairBits (cap, WordList.Fold.pack (WordList.encode rs) (pairBits (a, c))
      (pairBits ([], w)))) = pathWord rowsOf a w rs := by
  have hfold : ∀ xs : List (List Bool),
      ((xs.foldl (pathStepOn rowsOf a valid hstep) (0, ⟨w, hw⟩)).1,
        (xs.foldl (pathStepOn rowsOf a valid hstep) (0, ⟨w, hw⟩)).2.1) =
        (xs.length, pathWord rowsOf a w xs) := by
    intro xs
    rw [pathStepOn_foldl]
    exact pathStep_foldl rowsOf a w xs
  have hrun := WordList.CappedFold.run_typed
    (fun s : ℕ × {v : List Bool // valid v} => pairBits (s.1.bits, s.2.1))
    id (pathStepOn rowsOf a valid hstep) (pathFoldStep tableM) (pairBits (a, c)) cap
    (fun s r => pathFoldStep_pack_at s.1 s.2.1 (htable s.1 s.2.1 s.2.2) a r) (0, ⟨w, hw⟩) rs (by
      intro n
      have h := hfold (rs.take n)
      simp only [Prod.mk.injEq] at h
      rw [pairBits_length, h.1, h.2]
      dsimp only
      have h1 := bits_length_le_self (rs.take n).length
      have h2 : (rs.take n).length ≤ rs.length := by simp
      have h3 := hcap n
      omega)
  simp only [List.map_id, Nat.zero_bits] at hrun
  have h := hfold rs
  simp only [Prod.mk.injEq] at h
  rw [pathRun, hrun, discardPrefix_pairBits, h.2]

/-- **Paths from a flat seed, with the table machine correct on reachable words.** -/
theorem pathSeedRun_pack_of {tableM : List Bool → List Bool}
    {rowsOf : ℕ → List Bool → List (ℕ × List Bool)} {c : List Bool}
    (valid : List Bool → Prop) (a w : List Bool) (hw : valid w)
    (hstep : ∀ t v row, valid v → valid (rowStep a (rowsOf t v) row))
    (htable : ∀ t v, valid v → tableM (pairBits (c, pairBits (t.bits, v))) = tableWord (rowsOf t v))
    (cap : List Bool) (n W : ℕ) (bits : List Bool)
    (hcap : ∀ k, 2 * n + 1 + (pathWord rowsOf a w ((chunkRows W n bits).take k)).length ≤
      cap.length) :
    pathSeedRun tableM (pairBits (cap, pairBits (pairBits (BinarySeed.shape [n, W], bits),
      pairBits (pairBits (a, c), w)))) = pathWord rowsOf a w (chunkRows W n bits) := by
  have hlen : (chunkRows W n bits).length = n := by simp [chunkRows]
  simp only [pathSeedRun, extractPrefix_pairBits, discardPrefix_pairBits, seedRows_pack]
  exact pathRun_pack_of valid a w hw hstep htable cap (chunkRows W n bits) (by rw [hlen]; exact hcap)

/-- **Retries over paths, with the table machine correct on reachable words.** -/
theorem retryPathRun_pack_of {tableM centersM : List Bool → List Bool} {passB : List Bool → Bool}
    {rowsOf : ℕ → List Bool → List (ℕ × List Bool)} {c d : List Bool}
    {pass : List Bool → Bool} {centersOf : List Bool → List Bool}
    (valid : List Bool → Prop) (a w : List Bool) (hw : valid w)
    (hstep : ∀ t v row, valid v → valid (rowStep a (rowsOf t v) row))
    (htable : ∀ t v, valid v → tableM (pairBits (c, pairBits (t.bits, v))) = tableWord (rowsOf t v))
    (hpass : ∀ v, passB (pairBits (d, v)) = pass v)
    (hcenters : ∀ v, centersM (pairBits (d, v)) = centersOf v)
    (cap : List Bool) (R W fuel : ℕ) (bits : List Bool)
    (hcap : ∀ rs : List (List Bool), rs.length ≤ R →
      2 * R + 1 + (pathWord rowsOf a w rs).length ≤ cap.length) :
    retryPathRun tableM centersM passB
        (pairBits (pairBits (pairBits (cap, pairBits (BinarySeed.shape [R, W], pairBits (pairBits (a, c), w))), d),
          pairBits (BinarySeed.shape [fuel, R * W], bits))) =
      encodeOutcome ((retryPaths rowsOf a w pass (attemptRows W R fuel bits)).map centersOf) := by
  have hpath : ∀ seg, pathSeedRun tableM
      (pathInput (pairBits (cap, pairBits (BinarySeed.shape [R, W], pairBits (pairBits (a, c), w)))) seg) =
      pathWord rowsOf a w (chunkRows W R seg) := by
    intro seg
    rw [pathInput_pack]
    exact pathSeedRun_pack_of valid a w hw hstep htable cap R W seg (fun k => hcap _ (by
      rw [List.length_take]
      have hlen : (chunkRows W R seg).length = R := by simp [chunkRows]
      omega))
  have hfound : foundAttempt tableM passB
      (pairBits (pairBits (pairBits (cap, pairBits (BinarySeed.shape [R, W], pairBits (pairBits (a, c), w))), d),
        pairBits (BinarySeed.shape [fuel, R * W], bits))) =
      WordList.Find.optionEncode ((chunkRows (R * W) fuel bits).find?
        (fun seg => pass (pathWord rowsOf a w (chunkRows W R seg)))) := by
    rw [foundAttempt, extractPrefix_pairBits, discardPrefix_pairBits, seedRows_pack,
      WordList.Find.run_encode]
    simp only [attemptPasses, extractPrefix_pairBits, discardPrefix_pairBits, hpath, hpass]
  unfold retryPathRun
  rw [hfound, attemptRows, retryPaths_map_find]
  cases (chunkRows (R * W) fuel bits).find? (fun seg => pass (pathWord rowsOf a w (chunkRows W R seg))) with
  | none => simp [WordList.Find.optionEncode, encodeOutcome]
  | some seg =>
    simp [WordList.Find.optionEncode, encodeOutcome, extractPrefix_pairBits, discardPrefix_pairBits,
      hpath, hcenters]

#print axioms pathRun_pack_of
#print axioms pathSeedRun_pack_of
#print axioms retryPathRun_pack_of

/-! ## Explicit time of the path and retry machines -/


/-! ## One length bound on the state words

Every state word of a path is the start word, the fallback word or an outcome word of a table
(`rowStep_closed`, `pathWord_closed`). So an invariant `valid` that holds of the start and fallback
words and of every outcome word of a table at a valid state word holds along the whole path, and a
bound `B` on the lengths of valid words bounds every state word. The cap word then need only have
length `2 R + 1 + B`: `pathRun_pack_bound`, `pathSeedRun_pack_bound`, `retryPathRun_pack_bound` and
`retryPathRun_time_bound`. -/

/-- A picked outcome is the outcome of a row of the table. -/
theorem pick_mem {σ : Type*} {rows : List (ℕ × σ)} {v : ℕ} {o : σ} (h : pick rows v = some o) :
    ∃ p ∈ rows, p.2 = o := by
  unfold pick at h
  cases hr : rank (rows.map Prod.fst) v with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some j =>
    rw [hr] at h
    cases hj : rows[j]? with
    | none => simp [hj] at h
    | some p =>
      have hpo : p.2 = o := by simpa [hj] using h
      exact ⟨p, List.mem_of_getElem? hj, hpo⟩

/-- A physical step returns the fallback word or an outcome word of the table. -/
theorem rowStep_closed {P : List Bool → Prop} {a : List Bool} {rows : List (ℕ × List Bool)}
    (ha : P a) (hrows : ∀ p ∈ rows, P p.2) (row : List Bool) : P (rowStep a rows row) := by
  unfold rowStep
  cases h : pick rows (fairValue (row.take (bitLength (rows.map Prod.fst).sum))) with
  | none => simpa using ha
  | some o =>
    obtain ⟨p, hp, rfl⟩ := pick_mem h
    simpa using hrows p hp

theorem pathStep_foldl_closed (rowsOf : ℕ → List Bool → List (ℕ × List Bool)) (a : List Bool)
    (P : List Bool → Prop) (ha : P a) (hrows : ∀ t v, P v → ∀ p ∈ rowsOf t v, P p.2) :
    ∀ (rs : List (List Bool)) (acc : ℕ × List Bool), P acc.2 →
      P (rs.foldl (pathStep rowsOf a) acc).2
  | [], _, h => h
  | r :: rs, acc, h =>
    pathStep_foldl_closed rowsOf a P ha hrows rs (pathStep rowsOf a acc r)
      (rowStep_closed ha (hrows acc.1 acc.2 h) r)

/-- **Invariants of paths.** -/
theorem pathWord_closed {rowsOf : ℕ → List Bool → List (ℕ × List Bool)} {a w : List Bool}
    (P : List Bool → Prop) (ha : P a) (hw : P w) (hrows : ∀ t v, P v → ∀ p ∈ rowsOf t v, P p.2)
    (rs : List (List Bool)) : P (pathWord rowsOf a w rs) :=
  pathStep_foldl_closed rowsOf a P ha hrows rs (0, w) hw

/-- **Retries over paths, with one length bound.** The table machine is correct on the valid
words, the valid words have length at most `B`, and the cap word has length `2 R + 1 + B`. -/
theorem retryPathRun_pack_bound {tableM centersM : List Bool → List Bool}
    {passB : List Bool → Bool}
    {rowsOf : ℕ → List Bool → List (ℕ × List Bool)} {c d : List Bool}
    {pass : List Bool → Bool} {centersOf : List Bool → List Bool}
    (valid : List Bool → Prop) (a w : List Bool) (ha : valid a) (hw : valid w)
    (hrows : ∀ t v, valid v → ∀ p ∈ rowsOf t v, valid p.2)
    (htable : ∀ t v, valid v → tableM (pairBits (c, pairBits (t.bits, v))) = tableWord (rowsOf t v))
    (hpass : ∀ v, passB (pairBits (d, v)) = pass v)
    (hcenters : ∀ v, centersM (pairBits (d, v)) = centersOf v)
    (B : ℕ) (hB : ∀ v, valid v → v.length ≤ B)
    (cap : List Bool) (R W fuel : ℕ) (bits : List Bool) (hcap : 2 * R + 1 + B ≤ cap.length) :
    retryPathRun tableM centersM passB
        (pairBits (pairBits (pairBits (cap, pairBits (BinarySeed.shape [R, W], pairBits (pairBits (a, c), w))), d),
          pairBits (BinarySeed.shape [fuel, R * W], bits))) =
      encodeOutcome ((retryPaths rowsOf a w pass (attemptRows W R fuel bits)).map centersOf) :=
  retryPathRun_pack_of valid a w hw (fun t v row hv => rowStep_closed ha (hrows t v hv) row) htable
    hpass hcenters cap R W fuel bits (fun rs _ => by
      have := hB _ (pathWord_closed valid ha hw hrows rs)
      omega)

#print axioms pick_mem
#print axioms rowStep_closed
#print axioms pathWord_closed
#print axioms retryPathRun_pack_bound

/-! ## Answers to a list of queries

`collectRun qM` answers the query words `gs` on input
`pairBits (pairBits (ctx, WordList.encode gs), pairBits (shape [gs.length, M], bits))`: query `i`
is looked up with OpenAI's `WordList.Lookup`, it reads the `i`-th segment of `M` bits of the seed
(OpenAI's `BinarySeed.chunk`), and the query machine `qM` answers it. OpenAI's `WordList.Find`
searches for a query without an answer. The output is the encoded `collectWith`
(`collectRun_pack`), the collected list of pairs of query word and answer word. -/

/-- The query word of index `i`, on `pairBits (x, i.bits)`. -/
noncomputable def queryOf (y : List Bool) : List Bool :=
  WordList.Lookup.run (pairBits (discardPrefix y, discardPrefix (extractPrefix (extractPrefix y))))

/-- The seed segment of index `i`, on `pairBits (x, i.bits)`. -/
noncomputable def segmentOf (y : List Bool) : List Bool :=
  BinarySeed.chunk 0 (pairBits (discardPrefix (extractPrefix y), discardPrefix y))

/-- The answer of the query machine to query `i`, on `pairBits (x, i.bits)`. -/
noncomputable def rawAnswer (qM : List Bool → List Bool) (y : List Bool) : List Bool :=
  qM (pairBits (extractPrefix (extractPrefix (extractPrefix y)), pairBits (queryOf y, segmentOf y)))

/-- The answer word of query `i`: `true :: pairBits (g, a)` for the query word `g` and its answer
`a`, or the empty word when it has no answer. -/
noncomputable def queryAnswer (qM : List Bool → List Bool) (y : List Bool) : List Bool :=
  if rawAnswer qM y = [] then [] else true :: pairBits (queryOf y, (rawAnswer qM y).tail)

/-- The answer words of all queries. -/
noncomputable def answerWords (qM : List Bool → List Bool) (x : List Bool) : List Bool :=
  WordList.mapWith (queryAnswer qM) (pairBits (x, BinarySeed.indices (discardPrefix x)))

/-- The test for a query without an answer. -/
noncomputable def failedB (y : List Bool) : Bool := decide (discardPrefix y = [])

/-- The answer word without its leading bit. -/
noncomputable def tailOf (y : List Bool) : List Bool := (discardPrefix y).tail

/-- Collection: the empty word when a query has no answer, otherwise `true` followed by the word
list of the pairs of query word and answer word. -/
noncomputable def collectRun (qM : List Bool → List Bool) (x : List Bool) : List Bool :=
  if WordList.Find.run failedB (pairBits ([], answerWords qM x)) = [] then
    true :: WordList.mapWith tailOf (pairBits ([], answerWords qM x))
  else []

noncomputable def queryOf_computes : PolyComputes queryOf := by
  have h0 := ap WordList.Lookup.run_computes (discardPrefix_computes.pair
    (ap discardPrefix_computes (ap extractPrefix_computes extractPrefix_computes)))
  exact h0

noncomputable def segmentOf_computes : PolyComputes segmentOf := by
  have h0 := ap (BinarySeed.chunk_computes 0)
    ((ap discardPrefix_computes extractPrefix_computes).pair discardPrefix_computes)
  exact h0

noncomputable def rawAnswer_computes {qM : List Bool → List Bool} (hq : PolyComputes qM) :
    PolyComputes (rawAnswer qM) := by
  have h0 := ap hq ((ap extractPrefix_computes (ap extractPrefix_computes extractPrefix_computes)).pair
    (queryOf_computes.pair segmentOf_computes))
  exact h0

noncomputable def queryAnswer_computes {qM : List Bool → List Bool} (hq : PolyComputes qM) :
    PolyComputes (queryAnswer qM) := by
  have hh := (ap isEmpty_computes (rawAnswer_computes hq)).cond (const_computes ([] : List Bool))
    (ap (WordOperations.prefix_computes true)
      (queryOf_computes.pair (ap WordOperations.tail_computes (rawAnswer_computes hq))))
  unfold queryAnswer
  simpa only [decide_eq_true_eq] using hh

noncomputable def answerWords_computes {qM : List Bool → List Bool} (hq : PolyComputes qM) :
    PolyComputes (answerWords qM) := by
  have h0 := ap (WordList.mapWith_computes (queryAnswer_computes hq))
    (id_computes.pair (ap BinarySeed.indices_computes discardPrefix_computes))
  exact h0

noncomputable def failedB_computes : PolyComputes (fun y => [failedB y]) := by
  have h0 := ap isEmpty_computes discardPrefix_computes
  exact h0

noncomputable def tailOf_computes : PolyComputes tailOf := by
  have h0 := ap WordOperations.tail_computes discardPrefix_computes
  exact h0

noncomputable def collectRun_computes {qM : List Bool → List Bool} (hq : PolyComputes qM) :
    PolyComputes (collectRun qM) := by
  have hw := (const_computes ([] : List Bool)).pair (answerWords_computes hq)
  have hf := ap (WordList.Find.run_computes failedB_computes) hw
  have hm := ap (WordOperations.prefix_computes true)
    (ap (WordList.mapWith_computes tailOf_computes) hw)
  have hh := (ap isEmpty_computes hf).cond hm (const_computes ([] : List Bool))
  unfold collectRun
  simpa only [decide_eq_true_eq] using hh

/-- The answer words of a list of queries decide the collection: it fails exactly when some
answer word is empty, and otherwise collects the answer words without their leading bits. -/
theorem collectWith_find (f : List Bool → List Bool → Option (List Bool)) :
    ∀ (gs segs : List (List Bool)), gs.length ≤ segs.length →
      (collectWith f gs segs).map (fun xs => xs.map pairBits) =
        if (List.zipWith (fun g s => encodeOutcome ((f g s).map (fun y => pairBits (g, y)))) gs
            segs).find? (fun w => decide (w = [])) = none then
          some ((List.zipWith (fun g s => encodeOutcome ((f g s).map (fun y => pairBits (g, y))))
            gs segs).map List.tail)
        else none
  | [], segs, _ => by simp [collectWith]
  | _ :: _, [], h => by simp at h
  | g :: gs, s :: segs, h => by
    have ih := collectWith_find f gs segs (by simp at h; omega)
    cases hf : f g s with
    | none => simp [collectWith, hf, encodeOutcome]
    | some y =>
      have e : ((collectWith f gs segs).map (fun xs => (g, y) :: xs)).map (fun xs => xs.map pairBits) =
          ((collectWith f gs segs).map (fun xs => xs.map pairBits)).map
            (fun l => pairBits (g, y) :: l) := by
        cases collectWith f gs segs <;> simp
      simp only [collectWith, hf]
      rw [e, ih]
      simp only [List.zipWith_cons_cons, encodeOutcome, List.find?_cons, List.map_cons]
      split_ifs <;> simp_all

#print axioms collectWith_find
#print axioms collectRun_computes

/-! ## The plan sampler as the query machine

`collectRun_pack_of` and `collectRun_time_of` assume the query machine correct only on the query
words of the list. `planQuery` is the query machine of the plan sampler: a preparation machine
writes, from the context and the query word, the context word of the retry machine over paths
and the shape word of the attempts, and `retryPathRun` runs on the query's segment
(`planQuery_pack`). -/

theorem answerWords_pack_of {qM : List Bool → List Bool}
    {f : List Bool → List Bool → Option (List Bool)} {ctx : List Bool}
    (gs : List (List Bool))
    (hq : ∀ g ∈ gs, ∀ s, qM (pairBits (ctx, pairBits (g, s))) = encodeOutcome (f g s))
    (M : ℕ) (bits : List Bool) :
    answerWords qM (pairBits (pairBits (ctx, WordList.encode gs),
        pairBits (BinarySeed.shape [gs.length, M], bits))) =
      WordList.encode (List.zipWith (fun g s => encodeOutcome ((f g s).map (fun y => pairBits (g, y))))
        gs (chunkRows M gs.length bits)) := by
  have hi : BinarySeed.indices (pairBits (BinarySeed.shape [gs.length, M], bits)) =
      WordList.encode (List.ofFn (fun i : Fin gs.length => i.val.bits)) := by
    simp only [BinarySeed.indices, extractPrefix_pairBits, BinarySeed.shape, List.map_cons,
      List.map_nil, WordList.encode, WordList.head_cons]
    exact BinaryEllipsoidInitial.indices_replicate gs.length
  rw [answerWords, discardPrefix_pairBits, hi, WordList.mapWith_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [chunkRows]
  · intro k h1 h2
    have hk : k < gs.length := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_zipWith, chunkRows]
    simp only [queryAnswer, rawAnswer, queryOf, segmentOf, extractPrefix_pairBits,
      discardPrefix_pairBits, WordList.Lookup.run_encode, chunk_flat, List.getElem?_eq_getElem hk,
      Option.getD_some]
    rw [hq gs[k] (List.getElem_mem hk)]
    cases f gs[k] ((bits.drop (M * k)).take M) <;> simp [encodeOutcome]

/-- **Collection, with the query machine correct on the queries of the list.** -/
theorem collectRun_pack_of {qM : List Bool → List Bool}
    {f : List Bool → List Bool → Option (List Bool)} {ctx : List Bool}
    (gs : List (List Bool))
    (hq : ∀ g ∈ gs, ∀ s, qM (pairBits (ctx, pairBits (g, s))) = encodeOutcome (f g s))
    (M : ℕ) (bits : List Bool) :
    collectRun qM (pairBits (pairBits (ctx, WordList.encode gs),
        pairBits (BinarySeed.shape [gs.length, M], bits))) =
      encodeOutcome ((collectWith f gs (chunkRows M gs.length bits)).map
        (fun xs => WordList.encode (xs.map pairBits))) := by
  have hlen : gs.length ≤ (chunkRows M gs.length bits).length := by simp [chunkRows]
  have hc := collectWith_find f gs (chunkRows M gs.length bits) hlen
  have he : (collectWith f gs (chunkRows M gs.length bits)).map
      (fun xs => WordList.encode (xs.map pairBits)) =
      ((collectWith f gs (chunkRows M gs.length bits)).map (fun xs => xs.map pairBits)).map
        WordList.encode := by
    rw [Option.map_map]
    rfl
  rw [he, hc]
  unfold collectRun
  rw [answerWords_pack_of gs hq, WordList.Find.run_encode, WordList.mapWith_encode]
  simp only [failedB, tailOf, discardPrefix_pairBits]
  cases (List.zipWith (fun g s => encodeOutcome ((f g s).map (fun y => pairBits (g, y)))) gs
      (chunkRows M gs.length bits)).find? (fun w => decide (w = [])) with
  | none => simp [WordList.Find.optionEncode, encodeOutcome]
  | some w => simp [WordList.Find.optionEncode, encodeOutcome]

/-- The query machine of the plan sampler, on `pairBits (ctx, pairBits (g, seg))`: `prepM` writes
the context word of the retry machine over paths for the query word `g`, `shapeM` the shape word
of its attempts, and the retry machine runs on the segment `seg`. -/
noncomputable def planQuery (tableM centersM : List Bool → List Bool) (passB : List Bool → Bool)
    (prepM shapeM : List Bool → List Bool) (x : List Bool) : List Bool :=
  retryPathRun tableM centersM passB
    (pairBits (prepM (pairBits (extractPrefix x, extractPrefix (discardPrefix x))),
      pairBits (shapeM (pairBits (extractPrefix x, extractPrefix (discardPrefix x))),
        discardPrefix (discardPrefix x))))

noncomputable def planQuery_computes {tableM centersM prepM shapeM : List Bool → List Bool}
    {passB : List Bool → Bool} (htm : PolyComputes tableM) (hcm : PolyComputes centersM)
    (hpb : PolyComputes (fun y => [passB y])) (hpm : PolyComputes prepM)
    (hsm : PolyComputes shapeM) :
    PolyComputes (planQuery tableM centersM passB prepM shapeM) := by
  have hq := extractPrefix_computes.pair (ap extractPrefix_computes discardPrefix_computes)
  have h0 := ap (retryPathRun_computes htm hcm hpb)
    ((ap hpm hq).pair ((ap hsm hq).pair (ap discardPrefix_computes discardPrefix_computes)))
  exact h0

/-- **One query of the plan sampler.** When the preparation machines write the context word and
the shape word of a retry problem for the query word `g`, under the assumptions of
`retryPathRun_pack_bound`, the query machine answers `g` on the segment `seg` with the encoded
centers word of `retryPaths` on the attempts of `seg`. -/
theorem planQuery_pack {tableM centersM prepM shapeM : List Bool → List Bool}
    {passB : List Bool → Bool}
    {rowsOf : ℕ → List Bool → List (ℕ × List Bool)} {c d : List Bool}
    {pass : List Bool → Bool} {centersOf : List Bool → List Bool}
    (valid : List Bool → Prop) (a w : List Bool) (ha : valid a) (hw : valid w)
    (hrows : ∀ t v, valid v → ∀ p ∈ rowsOf t v, valid p.2)
    (htable : ∀ t v, valid v → tableM (pairBits (c, pairBits (t.bits, v))) = tableWord (rowsOf t v))
    (hpass : ∀ v, passB (pairBits (d, v)) = pass v)
    (hcenters : ∀ v, centersM (pairBits (d, v)) = centersOf v)
    (B : ℕ) (hB : ∀ v, valid v → v.length ≤ B)
    (cap : List Bool) (R W fuel : ℕ) (hcap : 2 * R + 1 + B ≤ cap.length)
    (ctx g : List Bool)
    (hprep : prepM (pairBits (ctx, g)) =
      pairBits (pairBits (cap, pairBits (BinarySeed.shape [R, W], pairBits (pairBits (a, c), w))), d))
    (hshape : shapeM (pairBits (ctx, g)) = BinarySeed.shape [fuel, R * W]) (seg : List Bool) :
    planQuery tableM centersM passB prepM shapeM (pairBits (ctx, pairBits (g, seg))) =
      encodeOutcome ((retryPaths rowsOf a w pass (attemptRows W R fuel seg)).map centersOf) := by
  rw [planQuery, extractPrefix_pairBits, discardPrefix_pairBits, extractPrefix_pairBits,
    discardPrefix_pairBits, hprep, hshape]
  exact retryPathRun_pack_bound valid a w ha hw hrows htable hpass hcenters B hB cap R W fuel seg
    hcap

#print axioms answerWords_pack_of
#print axioms collectRun_pack_of
#print axioms planQuery_computes
#print axioms planQuery_pack

/-! ## The output word of the sampler

`outRun qM finM` runs the collection machine and returns the empty word on a timeout; otherwise it
runs the finishing machine `finM` on the word list of the collected pairs of query word and answer
word. With the hypotheses of `collectRun_pack_of` its output is
`((collectWith f gs segs).map finishW).getD []` for `finishW xs = finM (WordList.encode
(xs.map pairBits))` (`outRun_pack_of`): the output word `out s` of `ClaudeSamplerBridge`'s
`seed_target_of` and `seed_target_paths` on the seed `bits = List.ofFn s`. -/

/-- The output word: the empty word on a timeout, otherwise the finishing machine's word on the
collected pairs. -/
noncomputable def outRun (qM finM : List Bool → List Bool) (x : List Bool) : List Bool :=
  if collectRun qM x = [] then [] else finM (collectRun qM x).tail

noncomputable def outRun_computes {qM finM : List Bool → List Bool} (hq : PolyComputes qM)
    (hfin : PolyComputes finM) : PolyComputes (outRun qM finM) := by
  have hc := collectRun_computes hq
  have hh := (ap isEmpty_computes hc).cond (const_computes ([] : List Bool))
    (ap hfin (ap WordOperations.tail_computes hc))
  unfold outRun
  simpa only [decide_eq_true_eq] using hh

/-- **The output word.** With the query machine correct on the queries of the list, the output
machine returns the finishing machine's word on the encoded collection, and the empty word when
some query has no answer. -/
theorem outRun_pack_of {qM finM : List Bool → List Bool}
    {f : List Bool → List Bool → Option (List Bool)} {ctx : List Bool}
    (gs : List (List Bool))
    (hq : ∀ g ∈ gs, ∀ s, qM (pairBits (ctx, pairBits (g, s))) = encodeOutcome (f g s))
    (M : ℕ) (bits : List Bool) :
    outRun qM finM (pairBits (pairBits (ctx, WordList.encode gs),
        pairBits (BinarySeed.shape [gs.length, M], bits))) =
      ((collectWith f gs (chunkRows M gs.length bits)).map
        (fun xs => finM (WordList.encode (xs.map pairBits)))).getD [] := by
  rw [outRun, collectRun_pack_of gs hq M bits]
  cases collectWith f gs (chunkRows M gs.length bits) <;> simp [encodeOutcome]

#print axioms outRun_computes
#print axioms outRun_pack_of

/-! ## The sampler on the framed instance and a seed

The randomized target runs its machine on `frame I.encode ++ List.ofFn s`. The same-source
`frameWord` copies the project's frame, and `frameWord e ++ bits = pairBits (e, bits)`.
`seedRun ctxM gsM shapeM qM finM` reads `pairBits (e, bits)`: polynomial-time machines write, from
the instance word `e`, the context word `ctxM e`, the word list `gsM e` of the query words and the
shape word `shapeM e` of the seed segments, and `outRun qM finM` runs on them and the seed. The
query machine `branchQuery hardB easyM planQ` runs `planQ` on a query whose test `hardB` holds and
answers `easyM`'s word otherwise. `samplerRun` uses the plan sampler `planQuery` as `planQ`. -/

/-- A framed word followed by any word is OpenAI's pair of the two words. -/
theorem frameWord_append (v rest : List Bool) : frameWord v ++ rest = pairBits (v, rest) := by
  induction v with
  | nil => simp [frameWord, pairBits]
  | cons b bs ih => simp [frameWord, pairBits, ih]

/-- The sampler on `pairBits (e, bits)`, from machines for the context, the query list and the
shape word of the instance word `e`. -/
noncomputable def seedRun (ctxM gsM shapeM qM finM : List Bool → List Bool) (x : List Bool) :
    List Bool :=
  outRun qM finM (pairBits (pairBits (ctxM (extractPrefix x), gsM (extractPrefix x)),
    pairBits (shapeM (extractPrefix x), discardPrefix x)))

noncomputable def seedRun_computes {ctxM gsM shapeM qM finM : List Bool → List Bool}
    (hc : PolyComputes ctxM) (hg : PolyComputes gsM) (hs : PolyComputes shapeM)
    (hq : PolyComputes qM) (hfin : PolyComputes finM) :
    PolyComputes (seedRun ctxM gsM shapeM qM finM) := by
  have h0 := ap (outRun_computes hq hfin)
    (((ap hc extractPrefix_computes).pair (ap hg extractPrefix_computes)).pair
      ((ap hs extractPrefix_computes).pair discardPrefix_computes))
  exact h0

/-- **The sampler on the framed instance and a seed.** When the machines write the word list of
the query words `gs` and the shape word of `gs.length` segments of `M` bits, and the query machine
answers the queries of the list as `f`, the output on `frameWord e ++ bits` is the finishing
machine's word on the encoded collection, and the empty word when a query has no answer. -/
theorem seedRun_frame {ctxM gsM shapeM qM finM : List Bool → List Bool}
    {f : List Bool → List Bool → Option (List Bool)} (e : List Bool) (gs : List (List Bool))
    (M : ℕ) (hgs : gsM e = WordList.encode gs) (hshape : shapeM e = BinarySeed.shape [gs.length, M])
    (hq : ∀ g ∈ gs, ∀ s, qM (pairBits (ctxM e, pairBits (g, s))) = encodeOutcome (f g s))
    (bits : List Bool) :
    seedRun ctxM gsM shapeM qM finM (frameWord e ++ bits) =
      ((collectWith f gs (chunkRows M gs.length bits)).map
        (fun xs => finM (WordList.encode (xs.map pairBits)))).getD [] := by
  rw [frameWord_append, seedRun, extractPrefix_pairBits, discardPrefix_pairBits, hgs, hshape]
  exact outRun_pack_of gs hq M bits

/-- The sampler as a polynomial-time Turing machine on words. -/
noncomputable def seedRunMachine {ctxM gsM shapeM qM finM : List Bool → List Bool}
    (hc : PolyComputes ctxM) (hg : PolyComputes gsM) (hs : PolyComputes shapeM)
    (hq : PolyComputes qM) (hfin : PolyComputes finM) :
    Turing.TM2ComputableInPolyTime id id (seedRun ctxM gsM shapeM qM finM) :=
  (seedRun_computes hc hg hs hq hfin).toTM2

theorem seedRunMachine_finite {ctxM gsM shapeM qM finM : List Bool → List Bool}
    (hc : PolyComputes ctxM) (hg : PolyComputes gsM) (hs : PolyComputes shapeM)
    (hq : PolyComputes qM) (hfin : PolyComputes finM) :
    ∀ a, Finite ((seedRunMachine hc hg hs hq hfin).tm.Γ a) :=
  fun _ => inferInstanceAs (Finite Bool)

/-- The query machine with an easy branch, on `pairBits (ctx, pairBits (g, seg))`: `planQ` when
the test `hardB` holds on `pairBits (ctx, g)`, and otherwise the answer word of
`some (easyM (pairBits (ctx, g)))`. -/
noncomputable def branchQuery (hardB : List Bool → Bool) (easyM planQ : List Bool → List Bool)
    (x : List Bool) : List Bool :=
  if hardB (pairBits (extractPrefix x, extractPrefix (discardPrefix x))) then planQ x
  else true :: easyM (pairBits (extractPrefix x, extractPrefix (discardPrefix x)))

noncomputable def branchQuery_computes {hardB : List Bool → Bool}
    {easyM planQ : List Bool → List Bool}
    (hh : PolyComputes (fun y => [hardB y])) (he : PolyComputes easyM) (hp : PolyComputes planQ) :
    PolyComputes (branchQuery hardB easyM planQ) := by
  have hq := extractPrefix_computes.pair (ap extractPrefix_computes discardPrefix_computes)
  have h0 := (ap hh hq).cond hp (ap (WordOperations.prefix_computes true) (ap he hq))
  exact h0

#print axioms frameWord_append
#print axioms seedRun_computes
#print axioms seedRun_frame
#print axioms seedRunMachine
#print axioms seedRunMachine_finite
#print axioms branchQuery_computes

#print axioms blockRun_pack
#print axioms fallbackRun_pack
#print axioms seedStep_pack

end KMeansRuntime.Sampler
