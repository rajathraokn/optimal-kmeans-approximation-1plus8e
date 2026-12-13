import ClaudeFinishSource
import GuessEnumerationMachine
import ClaudeGuessMachine
import GuessDistanceReader
import ClaudeFieldEntryMachine
import OAI.Combinatorics.KMedianRecovery.Recovery.Basic
import OAI.Combinatorics.KMedianRecovery.Encoding.Encode2
import OAI.Combinatorics.KMedianRecovery.Recovery.DecisionOps
import OAI.Combinatorics.KMedianRecovery.Encoding.Words
import OAI.Combinatorics.KMedianRecovery.Machines.LoopInput

/-!
# Machines for the finishing word

OpenAI's pinned Lean 4.34.1. The same-source `finishWord t c` (`ClaudeFinishSource`) reads the
word list of the coded answers and writes the mask of the project's finishing table
(`ClaudeFinishBridge`, Lean 4.20.1). This file builds polynomial-time binary machines for its
components, from OpenAI's machines and the Claude blocks of `ClaudeFieldLib`,
`ClaudeFieldEntryMachine`, `GuessEnumerationMachine` and `GuessDistanceReader`.

Encodings: a site index `i` is `i.bits`, a list of sites is the word list of their bits, a mask is
itself, and a rational `q` is OpenAI's `BinaryRational.encode q`.

* `decode_eq_ratOf`: OpenAI's `BinaryRational.decode` is the same-source `ratOf`.
* `distCtx`, `distCtx_dist`: the distance context of an instance word, from which `distW` reads
  the item `distAt e a b` (copied from `ClaudeGuessMachine`, where it is private).
* `distQ_computes`: the distance `ratOf (distAt e a b)` as a binary rational.
* `idxsM_computes`: the site list `idxs m` of a mask (OpenAI-format `maskIndices` of
  `ClaudeFieldLib`).
* `minRow_computes`: `minQ` of the distances from a site to a list of sites (`RationalMin`).
* `costM_computes`: the cost `costW` of a center mask for a client mask (`RationalArray.sumWords`).
* Mask operations (`ofFnM`, `unionM`, `diffM`, `eraseM`, `insertM`, `ofListM`), the earliest
  cheapest element (`cheapM`, a `WordList.Fold` scan), and the machines `pickM`, `eraseWM`, `isoM`,
  `chooseM`, `localM`, `atPrefixM`, `candM`, `padM`, `selM`, `lookupM`, `rawM`, `exactM` for the
  same-source `pickW`, `eraseW`, `isoW`, `chooseW`, `localW`, `atPrefixW`, `candW`, `padW`, `selW`,
  `lookupW`, `rawW`, `exactW`, each with a `_spec` total in the instance word and the masks.
* `finM_computes`, `finM_spec`: the finishing machine on word lists,
  `finM t c (WordList.encode L) = finishWord t c (listWord L)`; `finM_pairs` is the sampler-frame
  form on the coded answers.
* `normM_spec`: a total decoder of the input, `normM x = WordList.encode (itemsW x)`.
* `finishWord_computes : PolyComputes (finishWord t c)`, on every input word, and `finM_normM`.
-/

set_option maxHeartbeats 1500000

namespace KMeansRuntime.Finish

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic KMeansLP.FieldMachines KMeansRuntime.Format
open KMeansRuntime.Hard KMeansRuntime.Guess

private noncomputable def after {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) := hf.comp hg

/-! ## Distances -/

/-- OpenAI's `BinaryRational.decode` is the same-source `ratOf`. -/
theorem decode_eq_ratOf (w : List Bool) : BinaryRational.decode w = ratOf w := by
  simp only [BinaryRational.decode, BinaryRational.numerator, BinaryRational.denominator, ratOf,
    Signed.decode, Signed.sign, Signed.mag, signedValue, extractPrefix_eq, discardPrefix_eq,
    value_eq]

/-- The distance context of an instance word. -/
noncomputable def distCtx (e : List Bool) : List Bool := ctxOf (fullWord e)

noncomputable def distCtx_computes : PolyComputes distCtx := by
  unfold distCtx
  exact after ctxOf_computes fullWord_computes

theorem distCtx_dist (e : List Bool) (a b : ℕ) :
    distW (distCtx e) (pairBits (a.bits, b.bits)) = distAt e a b := by
  have hh : ratHead = ratHeadW := by
    funext w
    simp only [ratHead, ratHeadW, hdB, pairBits_eq, extractPrefix_eq, discardPrefix_eq]
  have ht : ratTail = ratTailW := by
    funext w
    simp only [ratTail, ratTailW, discardPrefix_eq]
  have hm (w : List Bool) : matrixWordOf w = matrixWord w := by
    simp only [matrixWordOf, matrixWord, facMaskOf, bodyOf, bodyWord, metricOf, metricWord,
      pairBits_eq, dropWords_eq, extractPrefix_eq, discardPrefix_eq]
  have hf : ctxFlat (distCtx e) = WordList.encode (itemsOf e) := by
    simp only [distCtx, ctxFlat, ctxOf, discardPrefix_pairBits, flatOf, hh, ht, hm,
      distanceStream_spec, itemsOf]
  have hn : ctxN (distCtx e) = firstWord e := by
    change extractPrefix (discardPrefix (discardPrefix (ctxOf (fullWord e)))) = firstWord e
    rw [ctxOf, discardPrefix_pairBits, discardPrefix_pairBits, extractPrefix_pairBits]
    change extractPrefix (extractPrefix (pairBits (e, unaryN e))) = firstWord e
    rw [extractPrefix_pairBits, extractPrefix_eq]
  rw [distW, hf, hn, extractPrefix_pairBits, discardPrefix_pairBits, value_bits, value_bits,
    WordList.Lookup.run_encode, distAt, value_eq]

/-- The distance of a pair of sites: on `pairBits (distCtx e, pairBits (a.bits, b.bits))` it is
`ratOf (distAt e a b)` as a binary rational. -/
noncomputable def distQ (x : List Bool) : List Bool :=
  BinaryRational.encode (BinaryRational.decode (distW (extractPrefix x) (discardPrefix x)))

noncomputable def distQ_computes : PolyComputes distQ := by
  unfold distQ
  exact RatOps.ofWords (distW_computes extractPrefix_computes discardPrefix_computes)

theorem distQ_spec (e : List Bool) (a b : ℕ) :
    distQ (pairBits (distCtx e, pairBits (a.bits, b.bits))) =
      BinaryRational.encode (ratOf (distAt e a b)) := by
  rw [distQ, extractPrefix_pairBits, discardPrefix_pairBits, distCtx_dist, decode_eq_ratOf]

#print axioms decode_eq_ratOf
#print axioms distCtx_dist
#print axioms distQ_computes
#print axioms distQ_spec

/-! ## Site lists of masks -/

/-- The site list of a mask, in OpenAI's word list format. -/
theorem maskIndices_idxs (m : List Bool) :
    maskIndices m = WordList.encode ((idxs m).map Nat.bits) := by
  rw [maskIndices_eq]
  rfl

/-! ## The least distance to a list of sites -/

/-- On `pairBits (pairBits (D, j.bits), i.bits)`: the distance from `j` to `i`. -/
noncomputable def rowDist (y : List Bool) : List Bool :=
  distQ (pairBits (extractPrefix (extractPrefix y),
    pairBits (discardPrefix (extractPrefix y), discardPrefix y)))

noncomputable def rowDist_computes : PolyComputes rowDist := by
  unfold rowDist
  exact after distQ_computes ((after extractPrefix_computes extractPrefix_computes).pair
    ((after discardPrefix_computes extractPrefix_computes).pair discardPrefix_computes))

/-- On `pairBits (pairBits (D, j.bits), sites)`: the least distance from `j` to the sites. -/
noncomputable def minRow (x : List Bool) : List Bool :=
  RationalMin.run (WordList.mapWith rowDist x)

noncomputable def minRow_computes : PolyComputes minRow := by
  unfold minRow
  exact after RationalMin.run_computes (WordList.mapWith_computes rowDist_computes)

theorem minRow_spec (e : List Bool) (j : ℕ) (l : List ℕ) :
    minRow (pairBits (pairBits (distCtx e, j.bits), WordList.encode (l.map Nat.bits))) =
      BinaryRational.encode (minQ (l.map (fun i => ratOf (distAt e j i)))) := by
  rw [minRow, WordList.mapWith_encode, List.map_map]
  have hl : (l.map ((fun w => rowDist (pairBits (pairBits (distCtx e, j.bits), w))) ∘ Nat.bits))
      = (l.map (fun i => ratOf (distAt e j i))).map BinaryRational.encode := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, rowDist, extractPrefix_pairBits, discardPrefix_pairBits,
      distQ_spec]
  rw [hl]
  exact RationalMin.run_encode _

#print axioms minRow_computes
#print axioms minRow_spec

/-! ## Costs -/

/-- On `pairBits (pairBits (D, sites), j.bits)`: the square of the least distance from `j` to
the sites. -/
noncomputable def summand (y : List Bool) : List Bool :=
  BinaryRational.encode
    (BinaryRational.decode (minRow (pairBits (pairBits (extractPrefix (extractPrefix y),
      discardPrefix y), discardPrefix (extractPrefix y)))) *
    BinaryRational.decode (minRow (pairBits (pairBits (extractPrefix (extractPrefix y),
      discardPrefix y), discardPrefix (extractPrefix y)))))

noncomputable def summand_computes : PolyComputes summand := by
  have hr : PolyComputes (fun y => pairBits (pairBits (extractPrefix (extractPrefix y),
      discardPrefix y), discardPrefix (extractPrefix y))) :=
    ((after extractPrefix_computes extractPrefix_computes).pair discardPrefix_computes).pair
      (after discardPrefix_computes extractPrefix_computes)
  have hm := RatOps.ofWords (after minRow_computes hr)
  unfold summand
  exact RatOps.mul hm hm

theorem summand_spec (e : List Bool) (l : List ℕ) (j : ℕ) :
    summand (pairBits (pairBits (distCtx e, WordList.encode (l.map Nat.bits)), j.bits)) =
      BinaryRational.encode (minQ (l.map (fun i => ratOf (distAt e j i))) ^ 2) := by
  rw [summand, extractPrefix_pairBits, extractPrefix_pairBits, discardPrefix_pairBits,
    discardPrefix_pairBits, minRow_spec, BinaryRational.decode_encode, pow_two]

/-- The site list of the second mask of `pairBits (D, pairBits (c, s))`. -/
noncomputable def sitesOf (x : List Bool) : List Bool := maskIndices (discardPrefix (discardPrefix x))

noncomputable def sitesOf_computes : PolyComputes sitesOf := by
  unfold sitesOf
  exact maskIndices_computes (after discardPrefix_computes discardPrefix_computes)

/-- On `pairBits (D, pairBits (c, s))`: the cost of the centers `s` for the clients `c`. -/
noncomputable def costM (x : List Bool) : List Bool :=
  if sitesOf x = [] then BinaryRational.encode 0
  else RationalArray.sumWords (WordList.mapWith summand
    (pairBits (pairBits (extractPrefix x, sitesOf x),
      maskIndices (extractPrefix (discardPrefix x)))))

noncomputable def costM_computes : PolyComputes costM := by
  have he : PolyComputes (fun x => [decide (sitesOf x = [])]) := after isEmpty_computes sitesOf_computes
  have hs := after RationalArray.sumWords_computes (WordList.mapWith_computes summand_computes |>
    after <| (extractPrefix_computes.pair sitesOf_computes).pair
      (maskIndices_computes (after extractPrefix_computes discardPrefix_computes)))
  have h := he.cond (const_computes (BinaryRational.encode 0)) hs
  unfold costM
  simpa only [decide_eq_true_eq] using h

theorem encode_eq_nil {l : List (List Bool)} : WordList.encode l = [] ↔ l = [] := by
  cases l with
  | nil => simp [WordList.encode]
  | cons a l => simp [WordList.encode, WordList.cons]

/-- **The cost machine.** -/
theorem costM_spec (e c s : List Bool) :
    costM (pairBits (distCtx e, pairBits (c, s))) =
      BinaryRational.encode (costW (fun a b => ratOf (distAt e a b)) c s) := by
  have hS : sitesOf (pairBits (distCtx e, pairBits (c, s))) =
      WordList.encode ((idxs s).map Nat.bits) := by
    rw [sitesOf, discardPrefix_pairBits, discardPrefix_pairBits, maskIndices_idxs]
  rw [costM, hS, costW]
  by_cases h : idxs s = []
  · rw [h]
    rfl
  · have h1 : ¬ WordList.encode ((idxs s).map Nat.bits) = [] := by
      rw [encode_eq_nil, List.map_eq_nil_iff]; exact h
    have h2 : (idxs s).isEmpty = false := by
      cases hl : idxs s with
      | nil => exact absurd hl h
      | cons a l => rfl
    simp only [h1, ↓reduceIte]
    rw [h2, extractPrefix_pairBits, discardPrefix_pairBits, extractPrefix_pairBits,
      maskIndices_idxs, WordList.mapWith_encode, List.map_map]
    have hl : ((idxs c).map ((fun w => summand (pairBits (pairBits (distCtx e,
        WordList.encode ((idxs s).map Nat.bits)), w))) ∘ Nat.bits)) =
        ((idxs c).map (fun j => minQ ((idxs s).map (fun i => ratOf (distAt e j i))) ^ 2)).map
          BinaryRational.encode := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, summand_spec]
    rw [hl]
    exact RationalArray.sumWords_encode _

#print axioms summand_computes
#print axioms summand_spec
#print axioms costM_computes
#print axioms costM_spec

/-! ## Masks -/

/-- Bit `i` of a mask `m`, read at `i.bits`. -/
noncomputable def bitB (m ib : List Bool) : Bool :=
  hdB (WordList.Lookup.run (pairBits (ib, explode m)))

noncomputable def bitB_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => [bitB (f x) (g x)]) := by
  unfold bitB
  exact hdB_computes (after WordList.Lookup.run_computes (hg.pair (explode_computes hf)))

theorem bitB_spec (m : List Bool) (i : ℕ) : bitB m i.bits = bit m i := by
  rw [bitB, explode_eq, WordList.Lookup.run_encode, bit, List.getElem?_map]
  cases m[i]? <;> rfl

theorem bits_inj {i j : ℕ} (h : i.bits = j.bits) : i = j := by
  rw [← value_bits i, h, value_bits]

theorem eqB_bits (i j : ℕ) : eqB i.bits j.bits = (i == j) := by
  rw [eqB, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  exact ⟨bits_inj, fun h => h ▸ rfl⟩

/-- On `pairBits (ctx, u)`: the mask of `|u|` bits whose bit `i` is the bit written by `P` on
`pairBits (ctx, i.bits)`. -/
noncomputable def ofFnM (P : List Bool → List Bool) (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith P
    (pairBits (extractPrefix x, WordList.Indices.run (explode (discardPrefix x)))))

noncomputable def ofFnM_computes {P : List Bool → List Bool} (hP : PolyComputes P) :
    PolyComputes (ofFnM P) := by
  unfold ofFnM
  exact concatWords_computes (after (WordList.mapWith_computes hP)
    (extractPrefix_computes.pair (after WordList.Indices.run_computes
      (explode_computes discardPrefix_computes))))

theorem ofFnM_spec (P : List Bool → List Bool) (p : ℕ → Bool) (ctx u : List Bool)
    (hP : ∀ i < u.length, P (pairBits (ctx, i.bits)) = [p i]) :
    ofFnM P (pairBits (ctx, u)) = mOfFn u.length p := by
  rw [ofFnM, extractPrefix_pairBits, discardPrefix_pairBits, explode_eq,
    WordList.Indices.run_encode, List.length_map, WordList.mapWith_encode, concatWords_encode,
    List.map_map, mOfFn]
  have h : (List.range u.length).map ((fun w => P (pairBits (ctx, w))) ∘ Nat.bits) =
      (List.range u.length).map (fun i => [p i]) := by
    apply List.map_congr_left
    intro i hi
    exact hP i (List.mem_range.mp hi)
  rw [h]
  induction (List.range u.length) with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]

/-- On `pairBits (pairBits (a, b), u)`: `mUnion |u| a b`. -/
noncomputable def unionM : List Bool → List Bool :=
  ofFnM (fun y => [bitB (extractPrefix (extractPrefix y)) (discardPrefix y) ||
    bitB (discardPrefix (extractPrefix y)) (discardPrefix y)])

noncomputable def unionM_computes : PolyComputes unionM := by
  unfold unionM
  exact ofFnM_computes (PolyComputes.or
    (bitB_computes (after extractPrefix_computes extractPrefix_computes) discardPrefix_computes)
    (bitB_computes (after discardPrefix_computes extractPrefix_computes) discardPrefix_computes))

theorem unionM_spec (a b u : List Bool) :
    unionM (pairBits (pairBits (a, b), u)) = mUnion u.length a b := by
  rw [unionM, mUnion]
  apply ofFnM_spec
  intro i _
  simp only [extractPrefix_pairBits, discardPrefix_pairBits, bitB_spec]

/-- On `pairBits (pairBits (a, b), u)`: `mDiff |u| a b`. -/
noncomputable def diffM : List Bool → List Bool :=
  ofFnM (fun y => [bitB (extractPrefix (extractPrefix y)) (discardPrefix y) &&
    !bitB (discardPrefix (extractPrefix y)) (discardPrefix y)])

noncomputable def diffM_computes : PolyComputes diffM := by
  unfold diffM
  exact ofFnM_computes (PolyComputes.and
    (bitB_computes (after extractPrefix_computes extractPrefix_computes) discardPrefix_computes)
    (PolyComputes.not (bitB_computes (after discardPrefix_computes extractPrefix_computes)
      discardPrefix_computes)))

theorem diffM_spec (a b u : List Bool) :
    diffM (pairBits (pairBits (a, b), u)) = mDiff u.length a b := by
  rw [diffM, mDiff]
  apply ofFnM_spec
  intro i _
  simp only [extractPrefix_pairBits, discardPrefix_pairBits, bitB_spec]

/-- On `pairBits (pairBits (a, j.bits), u)`: `mErase |u| a j`. -/
noncomputable def eraseM : List Bool → List Bool :=
  ofFnM (fun y => [bitB (extractPrefix (extractPrefix y)) (discardPrefix y) &&
    !eqB (discardPrefix y) (discardPrefix (extractPrefix y))])

noncomputable def eraseM_computes : PolyComputes eraseM := by
  unfold eraseM
  exact ofFnM_computes (PolyComputes.and
    (bitB_computes (after extractPrefix_computes extractPrefix_computes) discardPrefix_computes)
    (PolyComputes.not (eqB_computes discardPrefix_computes
      (after discardPrefix_computes extractPrefix_computes))))

theorem eraseM_spec (a u : List Bool) (j : ℕ) :
    eraseM (pairBits (pairBits (a, j.bits), u)) = mErase u.length a j := by
  rw [eraseM, mErase]
  apply ofFnM_spec
  intro i _
  simp only [extractPrefix_pairBits, discardPrefix_pairBits, bitB_spec, eqB_bits]

/-- On `pairBits (pairBits (a, j.bits), u)`: `mInsert |u| a j`. -/
noncomputable def insertM : List Bool → List Bool :=
  ofFnM (fun y => [bitB (extractPrefix (extractPrefix y)) (discardPrefix y) ||
    eqB (discardPrefix y) (discardPrefix (extractPrefix y))])

noncomputable def insertM_computes : PolyComputes insertM := by
  unfold insertM
  exact ofFnM_computes (PolyComputes.or
    (bitB_computes (after extractPrefix_computes extractPrefix_computes) discardPrefix_computes)
    (eqB_computes discardPrefix_computes (after discardPrefix_computes extractPrefix_computes)))

theorem insertM_spec (a u : List Bool) (j : ℕ) :
    insertM (pairBits (pairBits (a, j.bits), u)) = mInsert u.length a j := by
  rw [insertM, mInsert]
  apply ofFnM_spec
  intro i _
  simp only [extractPrefix_pairBits, discardPrefix_pairBits, bitB_spec, eqB_bits]

/-- On `pairBits (ib, w)`: a hit when the words are equal. -/
noncomputable def hitOp (y : List Bool) : List Bool :=
  if eqB (extractPrefix y) (discardPrefix y) then [true] else []

noncomputable def hitOp_computes : PolyComputes hitOp := by
  have h := (eqB_computes extractPrefix_computes discardPrefix_computes).cond
    (const_computes [true]) (const_computes [])
  unfold hitOp
  exact h

/-- On `pairBits (ib, list)`: whether the word `ib` is in the word list. -/
noncomputable def memB (x : List Bool) : Bool :=
  !decide (concatWords (WordList.mapWith hitOp x) = [])

noncomputable def memB_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => [memB (f x)]) := by
  unfold memB
  exact PolyComputes.not (after isEmpty_computes
    (concatWords_computes (after (WordList.mapWith_computes hitOp_computes) hf)))

theorem memB_spec (i : ℕ) (l : List ℕ) :
    memB (pairBits (i.bits, WordList.encode (l.map Nat.bits))) = l.contains i := by
  have hh : ∀ a : ℕ, ((fun w => hitOp (pairBits (i.bits, w))) ∘ Nat.bits) a =
      if i = a then [true] else [] := by
    intro a
    simp only [Function.comp_apply, hitOp, extractPrefix_pairBits, discardPrefix_pairBits,
      eqB_bits, beq_iff_eq]
  rw [memB, WordList.mapWith_encode, concatWords_encode, List.map_map,
    List.map_congr_left (fun a _ => hh a)]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.flatten_cons, List.contains_cons]
    by_cases h : i = a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      have hb : (i == a) = true := beq_iff_eq.mpr h
      rw [hb, Bool.true_or]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), List.nil_append, ih]
      have hb : (i == a) = false := beq_eq_false_iff_ne.mpr h
      rw [hb, Bool.false_or]

/-- On `pairBits (list, u)`: `mOfList |u| l`. -/
noncomputable def ofListM : List Bool → List Bool :=
  ofFnM (fun y => [memB (pairBits (discardPrefix y, extractPrefix y))])

noncomputable def ofListM_computes : PolyComputes ofListM := by
  unfold ofListM
  exact ofFnM_computes (memB_computes (discardPrefix_computes.pair extractPrefix_computes))

theorem ofListM_spec (l : List ℕ) (u : List Bool) :
    ofListM (pairBits (WordList.encode (l.map Nat.bits), u)) = mOfList u.length l := by
  rw [ofListM, mOfList]
  apply ofFnM_spec
  intro i _
  simp only [extractPrefix_pairBits, discardPrefix_pairBits, memB_spec]

/-- The image mask is the mask of the list of images. -/
theorem mImage_eq (n : ℕ) (l : List ℕ) (f : ℕ → ℕ) : mImage n l f = mOfList n (l.map f) := by
  rw [mImage, mOfList]
  congr 1
  funext j
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem, List.mem_map]
  simp only [beq_iff_eq]

#print axioms bitB_spec
#print axioms ofFnM_spec
#print axioms unionM_spec
#print axioms diffM_spec
#print axioms eraseM_spec
#print axioms insertM_spec
#print axioms memB_spec
#print axioms ofListM_spec
#print axioms mImage_eq

/-! ## Cheapest elements -/

/-- One step of the left scan for an earliest cheapest element. -/
def scanStep {σ : Type} (price : σ → ℚ) (s w : σ) : σ := if price w < price s then w else s

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- The left scan from `s` over `l` keeps `s` unless an element of `l` is strictly cheaper, and then
returns the earliest cheapest element of `l`. -/
theorem foldl_scanStep {σ : Type} (price : σ → ℚ) :
    ∀ (l : List σ) (s : σ), l.foldl (scanStep price) s =
      match cheapW price l with
      | none => s
      | some m => if price s ≤ price m then s else m
  | [], s => rfl
  | b :: l, s => by
    rw [List.foldl_cons, foldl_scanStep price l, cheapW]
    cases hc : cheapW price l with
    | none =>
      simp only [scanStep]
      by_cases h : price b < price s
      · simp [h, not_le.mpr h]
      · simp [h, le_of_not_gt h]
    | some m =>
      simp only [scanStep]
      by_cases h1 : price b < price s <;> by_cases h2 : price b ≤ price m <;>
        by_cases h3 : price s ≤ price m <;> simp only [h1, h2, h3, ↓reduceIte] <;>
        first
        | rfl
        | (exfalso; linarith)
        | (simp only [le_of_lt (lt_of_lt_of_le h1 h2), ↓reduceIte]; done)
        | (split_ifs <;> first | rfl | (exfalso; linarith))

theorem cheapW_cons {σ : Type} (price : σ → ℚ) (a : σ) (l : List σ) :
    cheapW price (a :: l) = some (l.foldl (scanStep price) a) := by
  rw [foldl_scanStep, cheapW]
  cases cheapW price l with
  | none => rfl
  | some m =>
    dsimp only
    split <;> rfl

/-- On `pairBits (ctx, pairBits (w, a))`: the word `w` if its price is strictly below the price of
`a`, else `a`. The price of an item is written by `Pr` on `pairBits (ctx, item)`. -/
noncomputable def chooseOp (Pr : List Bool → List Bool) (y : List Bool) : List Bool :=
  if BinaryRational.decode (Pr (pairBits (extractPrefix y, extractPrefix (discardPrefix y)))) <
      BinaryRational.decode (Pr (pairBits (extractPrefix y, discardPrefix (discardPrefix y))))
  then extractPrefix (discardPrefix y) else discardPrefix (discardPrefix y)

noncomputable def chooseOp_computes {Pr : List Bool → List Bool} (hPr : PolyComputes Pr) :
    PolyComputes (chooseOp Pr) := by
  have hw := after extractPrefix_computes discardPrefix_computes
  have ha := after discardPrefix_computes discardPrefix_computes
  have h := (RatOps.lt (RatOps.ofWords (after hPr (extractPrefix_computes.pair hw)))
    (RatOps.ofWords (after hPr (extractPrefix_computes.pair ha)))).cond hw ha
  unfold chooseOp
  simpa only [decide_eq_true_eq] using h

/-- On `pairBits (ctx, list)` with a nonempty word list: its earliest cheapest word. -/
noncomputable def cheapM (Pr : List Bool → List Bool) (x : List Bool) : List Bool :=
  WordList.Fold.run (chooseOp Pr) (3 * Polynomial.X + 3)
    (WordList.Fold.pack (WordList.tail (discardPrefix x)) (extractPrefix x)
      (WordList.head (discardPrefix x)))

noncomputable def cheapM_computes {Pr : List Bool → List Bool} (hPr : PolyComputes Pr) :
    PolyComputes (cheapM Pr) := by
  unfold cheapM
  exact after (WordList.Fold.run_computes (chooseOp_computes hPr) (3 * Polynomial.X + 3))
    (WordList.Fold.pack_computes (after WordList.tail_computes discardPrefix_computes)
      extractPrefix_computes (after WordList.head_computes discardPrefix_computes))

theorem fold_chooseOp {σ : Type} (enc : σ → List Bool) (Pr : List Bool → List Bool)
    (price : σ → ℚ) (ctx : List Bool) (S : List σ)
    (hPr : ∀ x ∈ S, Pr (pairBits (ctx, enc x)) = BinaryRational.encode (price x)) :
    ∀ (l : List σ) (s : σ), s ∈ S → (∀ x ∈ l, x ∈ S) →
      (l.map enc).foldl (WordList.Fold.operation (chooseOp Pr) ctx) (enc s) =
        enc (l.foldl (scanStep price) s)
  | [], _, _, _ => rfl
  | b :: l, s, hs, hl => by
    have hb : b ∈ S := hl b List.mem_cons_self
    have hstep : WordList.Fold.operation (chooseOp Pr) ctx (enc s) (enc b) =
        enc (scanStep price s b) := by
      simp only [WordList.Fold.operation, chooseOp, extractPrefix_pairBits,
        discardPrefix_pairBits, hPr b hb, hPr s hs, BinaryRational.decode_encode, scanStep]
      split <;> rfl
    rw [List.map_cons, List.foldl_cons, hstep, List.foldl_cons]
    have hs' : scanStep price s b ∈ S := by
      unfold scanStep
      split
      · exact hb
      · exact hs
    exact fold_chooseOp enc Pr price ctx S hPr l _ hs' (fun x hx => hl x (List.mem_cons_of_mem _ hx))

/-- **The cheapest-element machine**, on a nonempty list. -/
theorem cheapM_spec {σ : Type} (enc : σ → List Bool) (Pr : List Bool → List Bool)
    (price : σ → ℚ) (ctx : List Bool) (a : σ) (l : List σ)
    (hPr : ∀ x ∈ a :: l, Pr (pairBits (ctx, enc x)) = BinaryRational.encode (price x)) :
    cheapM Pr (pairBits (ctx, WordList.encode ((a :: l).map enc))) =
      enc ((cheapW price (a :: l)).getD a) := by
  rw [cheapW_cons, Option.getD_some, cheapM, discardPrefix_pairBits, extractPrefix_pairBits,
    List.map_cons, WordList.encode, WordList.tail_cons, WordList.head_cons]
  have hfold := fold_chooseOp enc Pr price ctx (a :: l) hPr l a List.mem_cons_self
    (fun x hx => List.mem_cons_of_mem _ hx)
  have hmem : ∀ (l' : List σ) (s : σ), s ∈ a :: l → (∀ x ∈ l', x ∈ a :: l) →
      l'.foldl (scanStep price) s ∈ a :: l := by
    intro l'
    induction l' with
    | nil => intro s hs _; exact hs
    | cons b l' ih =>
      intro s hs hl'
      rw [List.foldl_cons]
      apply ih _ _ (fun x hx => hl' x (List.mem_cons_of_mem _ hx))
      unfold scanStep
      split
      · exact hl' b List.mem_cons_self
      · exact hs
  rw [WordList.Fold.run_encode (chooseOp Pr) (3 * Polynomial.X + 3) ctx (enc a) (l.map enc)
    ((enc a).length + (WordList.encode (l.map enc)).length)]
  · exact hfold
  · intro n
    rw [← List.map_take, fold_chooseOp enc Pr price ctx (a :: l) hPr (l.take n) a
      List.mem_cons_self (fun x hx => List.mem_cons_of_mem _ (List.mem_of_mem_take hx))]
    have hm := hmem (l.take n) a List.mem_cons_self
      (fun x hx => List.mem_cons_of_mem _ (List.mem_of_mem_take hx))
    rcases List.mem_cons.mp hm with h | h
    · rw [h]; omega
    · have := WordList.length_member_le_encode (ws := l.map enc)
        (List.mem_map.mpr ⟨_, h, rfl⟩)
      omega
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, WordList.Fold.length_pack]
    omega

#print axioms foldl_scanStep
#print axioms cheapW_cons
#print axioms cheapM_computes
#print axioms cheapM_spec

/-! ## Picking a site, erasing a center, isolation -/

/-- On `pairBits (pairBits (ctx, fb.bits), s)`: `pickW s price fb`, the price of a site `i` being
written by `Pr` on `pairBits (ctx, i.bits)`. -/
noncomputable def pickM (Pr : List Bool → List Bool) (x : List Bool) : List Bool :=
  if maskIndices (discardPrefix x) = [] then discardPrefix (extractPrefix x)
  else cheapM Pr (pairBits (extractPrefix (extractPrefix x), maskIndices (discardPrefix x)))

noncomputable def pickM_computes {Pr : List Bool → List Bool} (hPr : PolyComputes Pr) :
    PolyComputes (pickM Pr) := by
  have hm := maskIndices_computes discardPrefix_computes
  have h := (after isEmpty_computes hm).cond (after discardPrefix_computes extractPrefix_computes)
    (after (cheapM_computes hPr) ((after extractPrefix_computes extractPrefix_computes).pair hm))
  unfold pickM
  simpa only [decide_eq_true_eq] using h

theorem pickM_spec (Pr : List Bool → List Bool) (price : ℕ → ℚ) (ctx s : List Bool) (fb : ℕ)
    (hPr : ∀ i ∈ idxs s, Pr (pairBits (ctx, i.bits)) = BinaryRational.encode (price i)) :
    pickM Pr (pairBits (pairBits (ctx, fb.bits), s)) = (pickW s price fb).bits := by
  rw [pickM, discardPrefix_pairBits, extractPrefix_pairBits, extractPrefix_pairBits,
    discardPrefix_pairBits, maskIndices_idxs, pickW]
  cases hl : idxs s with
  | nil => rfl
  | cons a l =>
    rw [hl] at hPr
    have hne : ¬ WordList.encode ((a :: l).map Nat.bits) = [] := by
      rw [encode_eq_nil]; simp
    simp only [hne, ↓reduceIte]
    rw [cheapM_spec Nat.bits Pr price ctx a l hPr, cheapW_cons]
    rfl

/-- The instance context: the distance context, a word of `n` bits and the client mask. -/
def gam (D u c : List Bool) : List Bool := pairBits (D, pairBits (u, c))

noncomputable def gD (g : List Bool) : List Bool := extractPrefix g
noncomputable def gU (g : List Bool) : List Bool := extractPrefix (discardPrefix g)
noncomputable def gC (g : List Bool) : List Bool := discardPrefix (discardPrefix g)

theorem gD_gam (D u c : List Bool) : gD (gam D u c) = D := by
  rw [gD, gam, extractPrefix_pairBits]
theorem gU_gam (D u c : List Bool) : gU (gam D u c) = u := by
  rw [gU, gam, discardPrefix_pairBits, extractPrefix_pairBits]
theorem gC_gam (D u c : List Bool) : gC (gam D u c) = c := by
  rw [gC, gam, discardPrefix_pairBits, discardPrefix_pairBits]

noncomputable def gD_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => gD (f x)) := by
  unfold gD
  exact after extractPrefix_computes hf
noncomputable def gU_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => gU (f x)) := by
  unfold gU
  exact after extractPrefix_computes (after discardPrefix_computes hf)
noncomputable def gC_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => gC (f x)) := by
  unfold gC
  exact after discardPrefix_computes (after discardPrefix_computes hf)

/-- On `pairBits (pairBits (Γ, t), i.bits)`: the cost of `t` without `i`. -/
noncomputable def erasePrice (y : List Bool) : List Bool :=
  costM (pairBits (gD (extractPrefix (extractPrefix y)), pairBits (gC (extractPrefix (extractPrefix y)),
    eraseM (pairBits (pairBits (discardPrefix (extractPrefix y), discardPrefix y),
      gU (extractPrefix (extractPrefix y)))))))

noncomputable def erasePrice_computes : PolyComputes erasePrice := by
  have hg := after extractPrefix_computes extractPrefix_computes
  have ht := after discardPrefix_computes extractPrefix_computes
  unfold erasePrice
  exact after costM_computes ((gD_computes hg).pair ((gC_computes hg).pair
    (after eraseM_computes ((ht.pair discardPrefix_computes).pair (gU_computes hg)))))

theorem erasePrice_spec (e u c t : List Bool) (i : ℕ) :
    erasePrice (pairBits (pairBits (gam (distCtx e) u c, t), i.bits)) =
      BinaryRational.encode (costW (fun a b => ratOf (distAt e a b)) c (mErase u.length t i)) := by
  rw [erasePrice]
  simp only [extractPrefix_pairBits, discardPrefix_pairBits, gD_gam, gC_gam, gU_gam]
  rw [eraseM_spec, costM_spec]

/-- On `pairBits (Γ, t)`: `eraseW |u| d c t`. -/
noncomputable def eraseWM (x : List Bool) : List Bool :=
  if maskIndices (discardPrefix x) = [] then discardPrefix x
  else eraseM (pairBits (pairBits (discardPrefix x,
    cheapM erasePrice (pairBits (x, maskIndices (discardPrefix x)))), gU (extractPrefix x)))

noncomputable def eraseWM_computes : PolyComputes eraseWM := by
  have hm := maskIndices_computes discardPrefix_computes
  have h := (after isEmpty_computes hm).cond discardPrefix_computes
    (after eraseM_computes ((discardPrefix_computes.pair
      (after (cheapM_computes erasePrice_computes) (id_computes.pair hm))).pair
      (gU_computes extractPrefix_computes)))
  unfold eraseWM
  simpa only [decide_eq_true_eq, id_eq] using h

theorem eraseWM_spec (e u c t : List Bool) :
    eraseWM (pairBits (gam (distCtx e) u c, t)) =
      eraseW u.length (fun a b => ratOf (distAt e a b)) c t := by
  rw [eraseWM, discardPrefix_pairBits, extractPrefix_pairBits, maskIndices_idxs, eraseW, gU_gam]
  cases hl : idxs t with
  | nil => rfl
  | cons a l =>
    have hne : ¬ WordList.encode ((a :: l).map Nat.bits) = [] := by
      rw [encode_eq_nil]; simp
    simp only [hne, ↓reduceIte]
    rw [cheapM_spec Nat.bits erasePrice _ _ a l (fun i _ => erasePrice_spec e u c t i),
      eraseM_spec, pickW, hl, cheapW_cons]

/-- On `pairBits (pairBits (Γ, t), i.bits)`: `isoW |u| d t i`. -/
noncomputable def isoM (y : List Bool) : List Bool :=
  if maskIndices (eraseM (pairBits (pairBits (discardPrefix (extractPrefix y), discardPrefix y),
      gU (extractPrefix (extractPrefix y))))) = [] then BinaryRational.encode 0
  else minRow (pairBits (pairBits (gD (extractPrefix (extractPrefix y)), discardPrefix y),
    maskIndices (eraseM (pairBits (pairBits (discardPrefix (extractPrefix y), discardPrefix y),
      gU (extractPrefix (extractPrefix y)))))))

noncomputable def isoM_computes : PolyComputes isoM := by
  have hg := after extractPrefix_computes extractPrefix_computes
  have ht := after discardPrefix_computes extractPrefix_computes
  have hm := maskIndices_computes (after eraseM_computes
    ((ht.pair discardPrefix_computes).pair (gU_computes hg)))
  have h := (after isEmpty_computes hm).cond (const_computes (BinaryRational.encode 0))
    (after minRow_computes (((gD_computes hg).pair discardPrefix_computes).pair hm))
  unfold isoM
  simpa only [decide_eq_true_eq] using h

theorem isoM_spec (e u c t : List Bool) (i : ℕ) :
    isoM (pairBits (pairBits (gam (distCtx e) u c, t), i.bits)) =
      BinaryRational.encode (isoW u.length (fun a b => ratOf (distAt e a b)) t i) := by
  rw [isoM]
  simp only [extractPrefix_pairBits, discardPrefix_pairBits, gD_gam, gU_gam]
  rw [eraseM_spec, maskIndices_idxs, isoW]
  cases hl : idxs (mErase u.length t i) with
  | nil => rfl
  | cons a l =>
    have hne : ¬ WordList.encode ((a :: l).map Nat.bits) = [] := by
      rw [encode_eq_nil]; simp
    simp only [hne, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
    rw [minRow_spec]

#print axioms pickM_spec
#print axioms erasePrice_spec
#print axioms eraseWM_computes
#print axioms eraseWM_spec
#print axioms isoM_computes
#print axioms isoM_spec

/-! ## The replacement of a center -/

/-- On `pairBits (pairBits (pairBits (D, i.bits), pairBits (Lw, m)), g.bits)`: whether `g` is in
`m` and `k · d(i, g) < L`. -/
noncomputable def nearPred (k : ℚ) (y : List Bool) : List Bool :=
  [bitB (discardPrefix (discardPrefix (extractPrefix y))) (discardPrefix y) &&
    decide (k * BinaryRational.decode (distQ (pairBits (extractPrefix (extractPrefix (extractPrefix y)),
      pairBits (discardPrefix (extractPrefix (extractPrefix y)), discardPrefix y)))) <
      BinaryRational.decode (extractPrefix (discardPrefix (extractPrefix y))))]

noncomputable def nearPred_computes (k : ℚ) : PolyComputes (nearPred k) := by
  have hc := after extractPrefix_computes extractPrefix_computes
  have hD := after extractPrefix_computes hc
  have hi := after discardPrefix_computes hc
  have hq := RatOps.ofWords (after distQ_computes (hD.pair (hi.pair discardPrefix_computes)))
  have hL := RatOps.ofWords (after extractPrefix_computes
    (after discardPrefix_computes extractPrefix_computes))
  have hm := after discardPrefix_computes (after discardPrefix_computes extractPrefix_computes)
  have h := PolyComputes.and (bitB_computes hm discardPrefix_computes)
    (RatOps.lt (RatOps.mul (RatOps.const k) hq) hL)
  unfold nearPred
  exact h

/-- On `pairBits (pairBits (pairBits (D, i.bits), pairBits (Lw, m)), u)`: the sites `g` of `m`
with `k · d(i, g) < L`. -/
noncomputable def nearM (k : ℚ) : List Bool → List Bool := ofFnM (nearPred k)

noncomputable def nearM_computes (k : ℚ) : PolyComputes (nearM k) := ofFnM_computes (nearPred_computes k)

theorem nearM_spec (k : ℚ) (e : List Bool) (i : ℕ) (L : ℚ) (m u : List Bool) :
    nearM k (pairBits (pairBits (pairBits (distCtx e, i.bits), pairBits (BinaryRational.encode L, m)), u)) =
      mFilter u.length m (fun g => decide (k * ratOf (distAt e i g) < L)) := by
  rw [nearM, mFilter]
  apply ofFnM_spec
  intro g _
  simp only [nearPred, extractPrefix_pairBits, discardPrefix_pairBits, bitB_spec, distQ_spec,
    BinaryRational.decode_encode]

/-- On `pairBits (pairBits (pairBits (D, cl), pairBits (v, u)), g.bits)`: the cost of `v` with `g`
for the clients `cl`. -/
noncomputable def choosePrice (y : List Bool) : List Bool :=
  costM (pairBits (extractPrefix (extractPrefix (extractPrefix y)),
    pairBits (discardPrefix (extractPrefix (extractPrefix y)),
      insertM (pairBits (pairBits (extractPrefix (discardPrefix (extractPrefix y)), discardPrefix y),
        discardPrefix (discardPrefix (extractPrefix y)))))))

noncomputable def choosePrice_computes : PolyComputes choosePrice := by
  have hc := after extractPrefix_computes extractPrefix_computes
  have hr := after discardPrefix_computes extractPrefix_computes
  unfold choosePrice
  exact after costM_computes ((after extractPrefix_computes hc).pair
    ((after discardPrefix_computes hc).pair (after insertM_computes
      (((after extractPrefix_computes hr).pair discardPrefix_computes).pair
        (after discardPrefix_computes hr)))))

theorem choosePrice_spec (e cl v u : List Bool) (g : ℕ) :
    choosePrice (pairBits (pairBits (pairBits (distCtx e, cl), pairBits (v, u)), g.bits)) =
      BinaryRational.encode (costW (fun a b => ratOf (distAt e a b)) cl (mInsert u.length v g)) := by
  simp only [choosePrice, extractPrefix_pairBits, discardPrefix_pairBits]
  rw [insertM_spec, costM_spec]

/-- Accessors of `pairBits (pairBits (Γ, pairBits (f, pairBits (v, t))), i.bits)`. -/
noncomputable def lG (y : List Bool) : List Bool := extractPrefix (extractPrefix y)
noncomputable def lF (y : List Bool) : List Bool := extractPrefix (discardPrefix (extractPrefix y))
noncomputable def lV (y : List Bool) : List Bool :=
  extractPrefix (discardPrefix (discardPrefix (extractPrefix y)))
noncomputable def lT (y : List Bool) : List Bool :=
  discardPrefix (discardPrefix (discardPrefix (extractPrefix y)))

noncomputable def lG_computes : PolyComputes lG := by
  unfold lG; exact after extractPrefix_computes extractPrefix_computes
noncomputable def lF_computes : PolyComputes lF := by
  unfold lF
  exact after extractPrefix_computes (after discardPrefix_computes extractPrefix_computes)
noncomputable def lV_computes : PolyComputes lV := by
  unfold lV
  exact after extractPrefix_computes (after discardPrefix_computes
    (after discardPrefix_computes extractPrefix_computes))
noncomputable def lT_computes : PolyComputes lT := by
  unfold lT
  exact after discardPrefix_computes (after discardPrefix_computes
    (after discardPrefix_computes extractPrefix_computes))

/-- The isolation word of the local input. -/
noncomputable def lIso (y : List Bool) : List Bool := isoM (pairBits (pairBits (lG y, lT y), discardPrefix y))

noncomputable def lIso_computes : PolyComputes lIso := by
  unfold lIso
  exact after isoM_computes ((lG_computes.pair lT_computes).pair discardPrefix_computes)

/-- On `pairBits (pairBits (Γ, pairBits (f, pairBits (v, t))), i.bits)`: `chooseW |u| d c f v t i`. -/
noncomputable def chooseM (y : List Bool) : List Bool :=
  pickM choosePrice (pairBits (pairBits (pairBits (pairBits (gD (lG y),
      nearM 3 (pairBits (pairBits (pairBits (gD (lG y), discardPrefix y), pairBits (lIso y, gC (lG y))),
        gU (lG y)))), pairBits (lV y, gU (lG y))), discardPrefix y),
    nearM 12 (pairBits (pairBits (pairBits (gD (lG y), discardPrefix y), pairBits (lIso y, lF y)),
      gU (lG y)))))

noncomputable def chooseM_computes : PolyComputes chooseM := by
  have hD := gD_computes lG_computes
  have hU := gU_computes lG_computes
  have hC := gC_computes lG_computes
  have hDi := hD.pair discardPrefix_computes
  have hCl := after (nearM_computes 3) ((hDi.pair (lIso_computes.pair hC)).pair hU)
  have hG := after (nearM_computes 12) ((hDi.pair (lIso_computes.pair lF_computes)).pair hU)
  unfold chooseM
  exact after (pickM_computes choosePrice_computes)
    ((((hD.pair hCl).pair (lV_computes.pair hU)).pair discardPrefix_computes).pair hG)

theorem chooseM_spec (e u c f v t : List Bool) (i : ℕ) :
    chooseM (pairBits (pairBits (gam (distCtx e) u c, pairBits (f, pairBits (v, t))), i.bits)) =
      (chooseW u.length (fun a b => ratOf (distAt e a b)) c f v t i).bits := by
  have hI : lIso (pairBits (pairBits (gam (distCtx e) u c, pairBits (f, pairBits (v, t))), i.bits)) =
      BinaryRational.encode (isoW u.length (fun a b => ratOf (distAt e a b)) t i) := by
    simp only [lIso, lG, lT, extractPrefix_pairBits, discardPrefix_pairBits]
    exact isoM_spec e u c t i
  rw [chooseM, hI]
  simp only [lG, lF, lV, extractPrefix_pairBits, discardPrefix_pairBits, gD_gam, gU_gam, gC_gam]
  rw [nearM_spec, nearM_spec, chooseW]
  exact pickM_spec choosePrice _ _ _ i (fun g _ => choosePrice_spec e _ v u g)

#print axioms nearM_spec
#print axioms choosePrice_spec
#print axioms chooseM_computes
#print axioms chooseM_spec

/-! ## Local outputs, prefixes and candidates -/

/-- On `pairBits (pairBits (Γ, pairBits (f, t)), pairBits (U, V))`: `localW |u| d c f t U V`. -/
noncomputable def localM (z : List Bool) : List Bool :=
  unionM (pairBits (pairBits (discardPrefix (discardPrefix z),
    ofListM (pairBits (WordList.mapWith chooseM
      (pairBits (pairBits (extractPrefix (extractPrefix z),
        pairBits (extractPrefix (discardPrefix (extractPrefix z)),
          pairBits (discardPrefix (discardPrefix z), discardPrefix (discardPrefix (extractPrefix z))))),
        maskIndices (diffM (pairBits (pairBits (discardPrefix (discardPrefix (extractPrefix z)),
          extractPrefix (discardPrefix z)), gU (extractPrefix (extractPrefix z))))))),
      gU (extractPrefix (extractPrefix z))))), gU (extractPrefix (extractPrefix z))))

noncomputable def localM_computes : PolyComputes localM := by
  have hG := after extractPrefix_computes extractPrefix_computes
  have hF := after extractPrefix_computes (after discardPrefix_computes extractPrefix_computes)
  have hT := after discardPrefix_computes (after discardPrefix_computes extractPrefix_computes)
  have hU := after extractPrefix_computes discardPrefix_computes
  have hV := after discardPrefix_computes discardPrefix_computes
  have hu := gU_computes hG
  have hs := maskIndices_computes (after diffM_computes ((hT.pair hU).pair hu))
  have hl := after (WordList.mapWith_computes chooseM_computes)
    ((hG.pair (hF.pair (hV.pair hT))).pair hs)
  unfold localM
  exact after unionM_computes ((hV.pair (after ofListM_computes (hl.pair hu))).pair hu)

theorem localM_spec (e u c f t U V : List Bool) :
    localM (pairBits (pairBits (gam (distCtx e) u c, pairBits (f, t)), pairBits (U, V))) =
      localW u.length (fun a b => ratOf (distAt e a b)) c f t U V := by
  simp only [localM, extractPrefix_pairBits, discardPrefix_pairBits, gU_gam]
  rw [diffM_spec, maskIndices_idxs, WordList.mapWith_encode, List.map_map]
  have hc : ((idxs (mDiff u.length t U)).map ((fun w => chooseM (pairBits (pairBits (gam (distCtx e) u c,
      pairBits (f, pairBits (V, t))), w))) ∘ Nat.bits)) =
      ((idxs (mDiff u.length t U)).map
        (chooseW u.length (fun a b => ratOf (distAt e a b)) c f V t)).map Nat.bits := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, chooseM_spec]
  rw [hc, ofListM_spec, unionM_spec, localW, mImage_eq]

/-- The guesses of length at most `t` over the words of a word list. -/
noncomputable def guessesM : ℕ → List Bool → List Bool
  | 0, _ => WordList.encode [[]]
  | t + 1, a => WordList.encode [[]] ++ tagMap [true] (pairProduct (pairBits (a, guessesM t a)))

noncomputable def guessesM_computes : (t : ℕ) → PolyComputes (guessesM t)
  | 0 => const_computes _
  | t + 1 => (const_computes _).append
      (tagMap_computes [true] (pairProduct_computes id_computes (guessesM_computes t)))

theorem guessesM_spec {σ : Type} (enc : σ → List Bool) (as : List σ) (t : ℕ) :
    guessesM t (WordList.encode (as.map enc)) =
      WordList.encode ((guessList as t).map (fun g => WordList.encode (g.map enc))) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [guessesM, ih, pairProduct_encode, tagMap_encode, ← WordList.encode_append]
    apply congrArg WordList.encode
    simp only [guessList, List.map_cons, List.singleton_append, List.cons.injEq,
      List.product, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    refine ⟨rfl, ?_⟩
    rfl

/-- On `pairBits (pairBits (pairBits (Γ, pairBits (f, t)), U-guess), V-guess)` read as a pair:
the local output of the masks of the two guesses. -/
noncomputable def localPair (y : List Bool) : List Bool :=
  localM (pairBits (extractPrefix y,
    pairBits (ofListM (pairBits (extractPrefix (discardPrefix y), gU (extractPrefix (extractPrefix y)))),
      ofListM (pairBits (discardPrefix (discardPrefix y), gU (extractPrefix (extractPrefix y)))))))

noncomputable def localPair_computes : PolyComputes localPair := by
  have hu := gU_computes (after extractPrefix_computes extractPrefix_computes)
  unfold localPair
  exact after localM_computes (extractPrefix_computes.pair
    ((after ofListM_computes ((after extractPrefix_computes discardPrefix_computes).pair hu)).pair
      (after ofListM_computes ((after discardPrefix_computes discardPrefix_computes).pair hu))))

/-- On `pairBits (pairBits (Γ, f), t)`: `atPrefixW |u| d c f t depth`, as a word list. -/
noncomputable def atPrefixM (depth : ℕ) (x : List Bool) : List Bool :=
  WordList.cons (discardPrefix x) (WordList.mapWith localPair
    (pairBits (pairBits (extractPrefix (extractPrefix x),
      pairBits (discardPrefix (extractPrefix x), discardPrefix x)),
      pairProduct (pairBits (guessesM depth (maskIndices (discardPrefix x)),
        guessesM depth (maskIndices (discardPrefix (extractPrefix x))))))))

noncomputable def atPrefixM_computes (depth : ℕ) : PolyComputes (atPrefixM depth) := by
  have hf := after discardPrefix_computes extractPrefix_computes
  unfold atPrefixM
  exact WordList.cons_computes discardPrefix_computes (after
    (WordList.mapWith_computes localPair_computes)
    (((after extractPrefix_computes extractPrefix_computes).pair (hf.pair discardPrefix_computes)).pair
      (pairProduct_computes
        (after (guessesM_computes depth) (maskIndices_computes discardPrefix_computes))
        (after (guessesM_computes depth) (maskIndices_computes hf)))))

theorem atPrefixM_spec (depth : ℕ) (e u c f t : List Bool) :
    atPrefixM depth (pairBits (pairBits (gam (distCtx e) u c, f), t)) =
      WordList.encode (atPrefixW u.length (fun a b => ratOf (distAt e a b)) c f t depth) := by
  simp only [atPrefixM, extractPrefix_pairBits, discardPrefix_pairBits]
  rw [maskIndices_idxs, maskIndices_idxs, guessesM_spec, guessesM_spec, pairProduct_encode,
    WordList.mapWith_encode, atPrefixW, WordList.encode]
  congr 1
  simp only [List.product, pairList, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1
  apply List.flatMap_congr
  intro g _
  apply List.map_congr_left
  intro h _
  simp only [Function.comp_apply, localPair, extractPrefix_pairBits, discardPrefix_pairBits, gU_gam,
    ofListM_spec, localM_spec]

/-- On `pairBits (pairBits (Γ, f), t)`: `candW |u| d c f depth s t`, as a word list. -/
noncomputable def candM (depth : ℕ) : ℕ → List Bool → List Bool
  | 0, x => atPrefixM depth x
  | s + 1, x => atPrefixM depth x ++
      candM depth s (pairBits (extractPrefix x,
        eraseWM (pairBits (extractPrefix (extractPrefix x), discardPrefix x))))

noncomputable def candM_computes (depth : ℕ) : (s : ℕ) → PolyComputes (candM depth s)
  | 0 => atPrefixM_computes depth
  | s + 1 => (atPrefixM_computes depth).append (after (candM_computes depth s)
      (extractPrefix_computes.pair (after eraseWM_computes
        ((after extractPrefix_computes extractPrefix_computes).pair discardPrefix_computes))))

theorem candM_spec (depth : ℕ) (e u c f : List Bool) : ∀ (s : ℕ) (t : List Bool),
    candM depth s (pairBits (pairBits (gam (distCtx e) u c, f), t)) =
      WordList.encode (candW u.length (fun a b => ratOf (distAt e a b)) c f depth s t)
  | 0, t => by rw [candM, atPrefixM_spec, candW]
  | s + 1, t => by
    rw [candM, atPrefixM_spec, candW, WordList.encode_append]
    simp only [extractPrefix_pairBits, discardPrefix_pairBits]
    rw [eraseWM_spec, candM_spec depth e u c f s]

#print axioms localM_spec
#print axioms guessesM_spec
#print axioms atPrefixM_spec
#print axioms candM_computes
#print axioms candM_spec

/-! ## Counting, inclusion, padding, selection and lookup -/

theorem bit_mOfFn {n : ℕ} {p : ℕ → Bool} {i : ℕ} (h : i < n) : bit (mOfFn n p) i = p i := by
  simp only [bit, mOfFn, List.getElem?_map, List.getElem?_range h, Option.map_some,
    Option.getD_some]

theorem idxs_mOfFn (n : ℕ) (p : ℕ → Bool) : idxs (mOfFn n p) = (List.range n).filter p := by
  have hl : (mOfFn n p).length = n := by simp [mOfFn]
  rw [idxs, hl]
  apply List.filter_congr
  intro i hi
  exact bit_mOfFn (List.mem_range.mp hi)

theorem flatten_encode {α : Type} (F : α → List (List Bool)) (l : List α) :
    (l.map (fun a => WordList.encode (F a))).flatten = WordList.encode (l.flatMap F) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatten_cons, ih, List.flatMap_cons,
      WordList.encode_append]

theorem flatMap_ite {α β : Type} (q : α → Bool) (g : α → β) (l : List α) :
    l.flatMap (fun a => if q a then [g a] else []) = (l.filter q).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases q a <;> rfl

/-- The number of set sites of a mask, as a binary rational. -/
noncomputable def cardM (m : List Bool) : List Bool :=
  RationalArray.sumWords (WordList.mapWith (fun _ => BinaryRational.encode 1)
    (pairBits ([], maskIndices m)))

noncomputable def cardM_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => cardM (f x)) := by
  unfold cardM
  exact after RationalArray.sumWords_computes (after (WordList.mapWith_computes
    (const_computes (BinaryRational.encode 1))) ((const_computes []).pair (maskIndices_computes hf)))

theorem cardM_spec (m : List Bool) : cardM m = BinaryRational.encode (mCard m : ℚ) := by
  have h : WordList.mapWith (fun _ => BinaryRational.encode 1) (pairBits ([], maskIndices m)) =
      RationalArray.encode ((idxs m).map (fun _ => (1 : ℚ))) := by
    rw [maskIndices_idxs, WordList.mapWith_encode, RationalArray.encode, List.map_map,
      List.map_map]
    simp only [Function.comp_def]
  have hs : ((idxs m).map (fun _ => (1 : ℚ))).sum = ((idxs m).length : ℚ) := by simp
  rw [cardM, h, RationalArray.sumWords_encode, mCard, hs]

/-- Inclusion of masks. -/
noncomputable def subB (a b : List Bool) : Bool :=
  decide (maskIndices (diffM (pairBits (pairBits (a, b), a))) = [])

noncomputable def subB_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => [subB (f x) (g x)]) := by
  unfold subB
  exact after isEmpty_computes (maskIndices_computes (after diffM_computes ((hf.pair hg).pair hf)))

theorem subB_spec (a b : List Bool) : subB a b = mSubset a b := by
  rw [subB, diffM_spec, maskIndices_idxs, mDiff, idxs_mOfFn, mSubset]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, encode_eq_nil, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, List.all_eq_true]
  simp only [idxs, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    not_and, Bool.not_eq_false]
  constructor
  · intro h x hx
    exact h x hx.1 hx.2
  · intro h x hx hb
    exact h x ⟨hx, hb⟩

/-- A natural number word as a binary rational. -/
theorem nat_cast_le (a b : ℕ) : decide ((a : ℚ) ≤ (b : ℚ)) = decide (a ≤ b) := by
  simp only [Nat.cast_le]

/-- On `pairBits (pairBits (f, kw), s)`: `validW f (value kw) s`. -/
noncomputable def validB (y : List Bool) : Bool :=
  !decide (maskIndices (discardPrefix y) = []) &&
    subB (discardPrefix y) (extractPrefix (extractPrefix y)) &&
    decide (BinaryRational.decode (cardM (discardPrefix y)) ≤
      (value (discardPrefix (extractPrefix y)) : ℚ))

noncomputable def validB_computes : PolyComputes (fun y => [validB y]) := by
  have h0 : PolyComputes (fun y => [decide (maskIndices (discardPrefix y) = [])]) :=
    after isEmpty_computes (maskIndices_computes discardPrefix_computes)
  have h1 := PolyComputes.not h0
  have h2 := subB_computes discardPrefix_computes (after extractPrefix_computes extractPrefix_computes)
  have h3 := RatOps.le (RatOps.ofWords (cardM_computes discardPrefix_computes))
    (RatOps.nat (after discardPrefix_computes extractPrefix_computes))
  have h := PolyComputes.and (PolyComputes.and h1 h2) h3
  unfold validB
  simpa only [BinaryRational.decode_encode] using h

theorem validB_spec (f kw s : List Bool) :
    validB (pairBits (pairBits (f, kw), s)) = validW f (value kw) s := by
  rw [validB, validW]
  simp only [extractPrefix_pairBits, discardPrefix_pairBits, maskIndices_idxs, encode_eq_nil,
    List.map_eq_nil_iff, subB_spec, cardM_spec, BinaryRational.decode_encode, Nat.cast_le]
  congr 1
  cases h : idxs s <;> rfl

/-- On `pairBits (ctx, S)`: the one-word list of `S` if `S` is valid, else the empty list. -/
noncomputable def validOp (y : List Bool) : List Bool :=
  if validB y then WordList.cons (discardPrefix y) [] else []

noncomputable def validOp_computes : PolyComputes validOp := by
  unfold validOp
  exact validB_computes.cond (WordList.cons_computes discardPrefix_computes (const_computes []))
    (const_computes [])

/-- On `pairBits (pairBits (f, kw), list)`: the valid masks of the list. -/
noncomputable def validM (x : List Bool) : List Bool := concatWords (WordList.mapWith validOp x)

noncomputable def validM_computes : PolyComputes validM := by
  unfold validM
  exact concatWords_computes (WordList.mapWith_computes validOp_computes)

theorem validM_spec (f kw : List Bool) (l : List (List Bool)) :
    validM (pairBits (pairBits (f, kw), WordList.encode l)) =
      WordList.encode (l.filter (validW f (value kw))) := by
  rw [validM, WordList.mapWith_encode, concatWords_encode]
  have h : ∀ S, validOp (pairBits (pairBits (f, kw), S)) =
      WordList.encode (if validW f (value kw) S then [S] else []) := by
    intro S
    rw [validOp, validB_spec, discardPrefix_pairBits]
    cases validW f (value kw) S <;> rfl
  simp only [h]
  rw [flatten_encode, flatMap_ite, List.map_id']

theorem take_range' {β : Type} (g : ℕ → β) (m : ℕ) : ∀ (l : List ℕ) (a : ℕ),
    ((List.range' a l.length).zip l).flatMap (fun pr => if pr.1 < m then [g pr.2] else []) =
      (l.take (m - a)).map g
  | [], _ => by simp
  | x :: l, a => by
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.flatMap_cons,
      take_range' g m l (a + 1)]
    by_cases h : a < m
    · have : m - a = (m - (a + 1)) + 1 := by omega
      rw [this, List.take_succ_cons, List.map_cons]
      simp [h]
    · have h1 : m - a = 0 := by omega
      have h2 : m - (a + 1) = 0 := by omega
      simp [h, h1, h2]

/-- On `pairBits (pairBits (cw, kw), pairBits (p.bits, i.bits))`: `[i.bits]` when
`p + card < k`, the card `cw` being a binary rational. -/
noncomputable def padOp (y : List Bool) : List Bool :=
  if decide ((value (extractPrefix (discardPrefix y)) : ℚ) +
      BinaryRational.decode (extractPrefix (extractPrefix y)) <
      (value (discardPrefix (extractPrefix y)) : ℚ))
  then WordList.cons (discardPrefix (discardPrefix y)) [] else []

noncomputable def padOp_computes : PolyComputes padOp := by
  have h := (RatOps.lt (RatOps.add (RatOps.nat (after extractPrefix_computes discardPrefix_computes))
    (RatOps.ofWords (after extractPrefix_computes extractPrefix_computes)))
    (RatOps.nat (after discardPrefix_computes extractPrefix_computes))).cond
    (WordList.cons_computes (after discardPrefix_computes discardPrefix_computes)
      (const_computes [])) (const_computes [])
  unfold padOp
  simpa only [BinaryRational.decode_encode] using h

/-- On `pairBits (pairBits (f, s), pairBits (kw, u))`: `padW |u| f s (value kw)`. -/
noncomputable def padM (x : List Bool) : List Bool :=
  unionM (pairBits (pairBits (discardPrefix (extractPrefix x),
    ofListM (pairBits (concatWords (WordList.mapWith padOp
      (pairBits (pairBits (cardM (discardPrefix (extractPrefix x)), extractPrefix (discardPrefix x)),
        WordList.Zip.run (pairBits (WordList.Indices.run (maskIndices (diffM (pairBits (extractPrefix x,
          discardPrefix (discardPrefix x))))), maskIndices (diffM (pairBits (extractPrefix x,
          discardPrefix (discardPrefix x))))))))), discardPrefix (discardPrefix x)))),
    discardPrefix (discardPrefix x)))

noncomputable def padM_computes : PolyComputes padM := by
  have hs := after discardPrefix_computes extractPrefix_computes
  have hk := after extractPrefix_computes discardPrefix_computes
  have hu := after discardPrefix_computes discardPrefix_computes
  have hL := maskIndices_computes (after diffM_computes (extractPrefix_computes.pair hu))
  have hZ := after WordList.Zip.run_computes ((after WordList.Indices.run_computes hL).pair hL)
  have hT := concatWords_computes (after (WordList.mapWith_computes padOp_computes)
    (((cardM_computes hs).pair hk).pair hZ))
  unfold padM
  exact after unionM_computes ((hs.pair (after ofListM_computes (hT.pair hu))).pair hu)

theorem padM_spec (f s kw u : List Bool) :
    padM (pairBits (pairBits (f, s), pairBits (kw, u))) = padW u.length f s (value kw) := by
  simp only [padM, extractPrefix_pairBits, discardPrefix_pairBits]
  rw [diffM_spec, maskIndices_idxs, WordList.Indices.run_encode, List.length_map,
    WordList.Zip.run_encode, WordList.mapWith_encode, concatWords_encode, List.zip_map,
    List.map_map, List.map_map]
  have hop : ∀ pr : ℕ × ℕ, (((fun w => padOp (pairBits (pairBits (cardM s, kw), w))) ∘ pairBits) ∘
      Prod.map Nat.bits Nat.bits) pr =
      WordList.encode (if pr.1 < value kw - mCard s then [pr.2.bits] else []) := by
    intro pr
    simp only [Function.comp_apply, Prod.map, padOp, extractPrefix_pairBits,
      discardPrefix_pairBits, value_bits, cardM_spec, BinaryRational.decode_encode]
    have hc : ((pr.1 : ℚ) + (mCard s : ℚ) < (value kw : ℚ)) ↔ pr.1 < value kw - mCard s := by
      rw [← Nat.cast_add, Nat.cast_lt]
      omega
    by_cases h : pr.1 < value kw - mCard s
    · simp only [h, ↓reduceIte, decide_eq_true (hc.mpr h)]
      rfl
    · simp only [h, ↓reduceIte, decide_eq_false (mt hc.mp h)]
      rfl
  rw [List.map_congr_left (fun pr _ => hop pr), flatten_encode, List.range_eq_range',
    take_range' Nat.bits (value kw - mCard s) (idxs (mDiff u.length f s)) 0, Nat.sub_zero,
    ofListM_spec, unionM_spec, padW]

/-- On `pairBits (pairBits (Γ, kw), pairBits (g, a))`: `selW |u| c g (value kw) a`. -/
noncomputable def selM (x : List Bool) : List Bool :=
  if decide (BinaryRational.decode (cardM (extractPrefix (discardPrefix x))) ≤
      (value (discardPrefix (extractPrefix x)) : ℚ)) then extractPrefix (discardPrefix x)
  else if subB (gC (extractPrefix (extractPrefix x))) (extractPrefix (discardPrefix x)) &&
      decide (BinaryRational.decode (cardM (gC (extractPrefix (extractPrefix x)))) ≤
        (value (discardPrefix (extractPrefix x)) : ℚ))
    then padM (pairBits (pairBits (extractPrefix (discardPrefix x), gC (extractPrefix (extractPrefix x))),
      pairBits (discardPrefix (extractPrefix x), gU (extractPrefix (extractPrefix x)))))
    else discardPrefix (discardPrefix x)

noncomputable def selM_computes : PolyComputes selM := by
  have hG := after extractPrefix_computes extractPrefix_computes
  have hk := after discardPrefix_computes extractPrefix_computes
  have hg := after extractPrefix_computes discardPrefix_computes
  have ha := after discardPrefix_computes discardPrefix_computes
  have hC := gC_computes hG
  have hU := gU_computes hG
  have hkq := RatOps.nat hk
  have c1 := RatOps.le (RatOps.ofWords (cardM_computes hg)) hkq
  have c2 := PolyComputes.and (subB_computes hC hg) (RatOps.le (RatOps.ofWords (cardM_computes hC)) hkq)
  have hp := after padM_computes ((hg.pair hC).pair (hk.pair hU))
  have h := c1.cond hg (c2.cond hp ha)
  unfold selM
  simpa only [BinaryRational.decode_encode] using h

theorem selM_spec (D u c kw g a : List Bool) :
    selM (pairBits (pairBits (gam D u c, kw), pairBits (g, a))) = selW u.length c g (value kw) a := by
  simp only [selM, extractPrefix_pairBits, discardPrefix_pairBits, gC_gam, gU_gam, cardM_spec,
    BinaryRational.decode_encode, Nat.cast_le, subB_spec, padM_spec, selW]

/-- On `pairBits (key, x)`: the one-word list of the answer of `x` when its restriction is `key`. -/
noncomputable def hitL (y : List Bool) : List Bool :=
  if eqB (discardPrefix (extractPrefix (discardPrefix y))) (extractPrefix y)
  then WordList.cons (discardPrefix (discardPrefix y)) [] else []

noncomputable def hitL_computes : PolyComputes hitL := by
  have h := (eqB_computes (after discardPrefix_computes (after extractPrefix_computes discardPrefix_computes))
    extractPrefix_computes).cond (WordList.cons_computes
      (after discardPrefix_computes discardPrefix_computes) (const_computes [])) (const_computes [])
  unfold hitL
  exact h

/-- On `pairBits (pairBits (key, u), list)`: the answer of `key`, the empty mask if none. -/
noncomputable def lookupM (x : List Bool) : List Bool :=
  if concatWords (WordList.mapWith hitL (pairBits (extractPrefix (extractPrefix x), discardPrefix x))) = []
  then ofFnM (fun _ => [false]) (pairBits ([], discardPrefix (extractPrefix x)))
  else WordList.head (concatWords (WordList.mapWith hitL
    (pairBits (extractPrefix (extractPrefix x), discardPrefix x))))

noncomputable def lookupM_computes : PolyComputes lookupM := by
  have hh := concatWords_computes (after (WordList.mapWith_computes hitL_computes)
    ((after extractPrefix_computes extractPrefix_computes).pair discardPrefix_computes))
  have h0 : PolyComputes (fun x => [decide (concatWords (WordList.mapWith hitL
      (pairBits (extractPrefix (extractPrefix x), discardPrefix x))) = [])]) := after isEmpty_computes hh
  have h := h0.cond (after (ofFnM_computes (const_computes [false]))
    ((const_computes []).pair (after discardPrefix_computes extractPrefix_computes)))
    (after WordList.head_computes hh)
  unfold lookupM
  simpa only [decide_eq_true_eq] using h

theorem lookupW_flatMap (key : List Bool) : ∀ xs : List (List Bool),
    lookupW key (xs.map (fun x => (restWord (firstWord x), restWord x))) =
      (xs.flatMap (fun x => if decide (restWord (firstWord x) = key) then [restWord x] else [])).head?
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, lookupW, List.flatMap_cons, lookupW_flatMap key l]
    by_cases h : restWord (firstWord a) = key
    · simp [h]
    · simp [h]

theorem head_encode_cons (a : List Bool) (l : List (List Bool)) :
    WordList.head (WordList.encode (a :: l)) = a := WordList.head_cons a _

theorem lookupM_spec (key u : List Bool) (xs : List (List Bool)) :
    lookupM (pairBits (pairBits (key, u), WordList.encode xs)) =
      (lookupW key (xs.map (fun x => (restWord (firstWord x), restWord x)))).getD
        (mOfFn u.length (fun _ => false)) := by
  have hh : ∀ x, hitL (pairBits (key, x)) = WordList.encode
      (if decide (restWord (firstWord x) = key) then [restWord x] else []) := by
    intro x
    rw [hitL, extractPrefix_pairBits, discardPrefix_pairBits, extractPrefix_eq, discardPrefix_eq,
      eqB]
    by_cases h : restWord (firstWord x) = key
    · simp only [h, decide_true, ↓reduceIte]; rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  have hc : concatWords (WordList.mapWith hitL (pairBits (key, WordList.encode xs))) =
      WordList.encode (xs.flatMap
        (fun x => if decide (restWord (firstWord x) = key) then [restWord x] else [])) := by
    rw [WordList.mapWith_encode, concatWords_encode]
    simp only [hh]
    exact flatten_encode _ xs
  rw [lookupM, extractPrefix_pairBits, extractPrefix_pairBits, discardPrefix_pairBits,
    discardPrefix_pairBits, hc, lookupW_flatMap]
  cases xs.flatMap (fun x => if decide (restWord (firstWord x) = key) then [restWord x] else []) with
  | nil =>
    simp only [encode_eq_nil, ↓reduceIte, List.head?_nil, Option.getD_none]
    exact ofFnM_spec _ _ _ _ (fun _ _ => rfl)
  | cons a l =>
    simp only [encode_eq_nil, reduceCtorEq, ↓reduceIte, List.head?_cons, Option.getD_some]
    exact head_encode_cons a l

#print axioms cardM_spec
#print axioms subB_spec
#print axioms validB_spec
#print axioms validM_spec
#print axioms padM_spec
#print axioms selM_spec
#print axioms lookupM_spec

/-! ## The raw candidates, the exact reduction and the finishing machine -/

noncomputable def rG (y : List Bool) : List Bool := extractPrefix (extractPrefix (extractPrefix y))
noncomputable def rK (y : List Bool) : List Bool := discardPrefix (extractPrefix (extractPrefix y))
noncomputable def rL (y : List Bool) : List Bool := discardPrefix (extractPrefix y)
noncomputable def rM (y : List Bool) : List Bool := discardPrefix (discardPrefix y)

noncomputable def rG_computes : PolyComputes rG := by
  unfold rG; exact after extractPrefix_computes (after extractPrefix_computes extractPrefix_computes)
noncomputable def rK_computes : PolyComputes rK := by
  unfold rK; exact after discardPrefix_computes (after extractPrefix_computes extractPrefix_computes)
noncomputable def rL_computes : PolyComputes rL := by
  unfold rL; exact after discardPrefix_computes extractPrefix_computes
noncomputable def rM_computes : PolyComputes rM := by
  unfold rM; exact after discardPrefix_computes discardPrefix_computes

/-- On `pairBits (pairBits (pairBits (Γ, kw), list), pairBits (e, m))`: the candidates of the
restriction `m`. -/
noncomputable def rawOp (depth s : ℕ) (y : List Bool) : List Bool :=
  if maskIndices (rM y) = [] then []
  else candM depth s (pairBits (pairBits (rG y, rM y), selM (pairBits (pairBits (rG y, rK y),
    pairBits (rM y, lookupM (pairBits (pairBits (rM y, gU (rG y)), rL y)))))))

noncomputable def rawOp_computes (depth s : ℕ) : PolyComputes (rawOp depth s) := by
  have h0 : PolyComputes (fun y => [decide (maskIndices (rM y) = [])]) :=
    after isEmpty_computes (maskIndices_computes rM_computes)
  have hl := after lookupM_computes ((rM_computes.pair (gU_computes rG_computes)).pair rL_computes)
  have hs := after selM_computes ((rG_computes.pair rK_computes).pair (rM_computes.pair hl))
  have h := h0.cond (const_computes []) (after (candM_computes depth s)
    ((rG_computes.pair rM_computes).pair hs))
  unfold rawOp
  simpa only [decide_eq_true_eq] using h

/-- On `pairBits (pairBits (pairBits (Γ, kw), list), e)`: `rawW`, as a word list. -/
noncomputable def rawM (depth s : ℕ) (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith (rawOp depth s) (pairBits (extractPrefix x, guessWord depth (discardPrefix x))))

noncomputable def rawM_computes (depth s : ℕ) : PolyComputes (rawM depth s) := by
  unfold rawM
  exact concatWords_computes (after (WordList.mapWith_computes (rawOp_computes depth s))
    (extractPrefix_computes.pair (after (guessWord_computes depth) discardPrefix_computes)))

/-- The collected answers of the input list. -/
def ansOf (xs : List (List Bool)) : List (List Bool × List Bool) :=
  xs.map (fun x => (restWord (firstWord x), restWord x))

theorem rawM_spec (depth s : ℕ) (e u c kw : List Bool) (xs : List (List Bool)) :
    rawM depth s (pairBits (pairBits (pairBits (gam (distCtx e) u c, kw), WordList.encode xs), e)) =
      WordList.encode (rawW u.length (fun a b => ratOf (distAt e a b)) c (value kw) depth s
        (ansOf xs) e) := by
  have hop : ∀ m, rawOp depth s (pairBits (pairBits (pairBits (gam (distCtx e) u c, kw),
      WordList.encode xs), pairBits (e, m))) = WordList.encode
      (if (idxs m).isEmpty then []
        else candW u.length (fun a b => ratOf (distAt e a b)) c m depth s
          (selW u.length c m (value kw) ((lookupW m (ansOf xs)).getD (mOfFn u.length (fun _ => false))))) := by
    intro m
    simp only [rawOp, rG, rK, rL, rM, extractPrefix_pairBits, discardPrefix_pairBits, gU_gam,
      maskIndices_idxs, lookupM_spec, selM_spec, candM_spec, ansOf]
    cases idxs m with
    | nil => rfl
    | cons a l =>
      simp only [encode_eq_nil, List.map_cons, reduceCtorEq, ↓reduceIte, List.isEmpty_cons,
        Bool.false_eq_true]
  rw [rawM, extractPrefix_pairBits, discardPrefix_pairBits, guessWord, ← wordListEncode_eq,
    WordList.mapWith_encode, concatWords_encode, List.map_map]
  simp only [Function.comp_def, ← pairBits_eq, hop]
  rw [flatten_encode, rawW]

/-- The price of a center mask: its cost for the clients of `Γ`. -/
noncomputable def costPr (y : List Bool) : List Bool :=
  costM (pairBits (gD (extractPrefix y), pairBits (gC (extractPrefix y), discardPrefix y)))

noncomputable def costPr_computes : PolyComputes costPr := by
  unfold costPr
  exact after costM_computes ((gD_computes extractPrefix_computes).pair
    ((gC_computes extractPrefix_computes).pair discardPrefix_computes))

theorem costPr_spec (e u c S : List Bool) :
    costPr (pairBits (gam (distCtx e) u c, S)) =
      BinaryRational.encode (costW (fun a b => ratOf (distAt e a b)) c S) := by
  rw [costPr, extractPrefix_pairBits, discardPrefix_pairBits, gD_gam, gC_gam, costM_spec]

noncomputable def eG (x : List Bool) : List Bool := rG (extractPrefix x)
noncomputable def eK (x : List Bool) : List Bool := rK (extractPrefix x)

noncomputable def eG_computes : PolyComputes eG := by
  unfold eG; exact after rG_computes extractPrefix_computes
noncomputable def eK_computes : PolyComputes eK := by
  unfold eK; exact after rK_computes extractPrefix_computes

/-- The valid candidates. -/
noncomputable def validCands (depth s : ℕ) (x : List Bool) : List Bool :=
  validM (pairBits (pairBits (discardPrefix x, eK x), rawM depth s (extractPrefix x)))

noncomputable def validCands_computes (depth s : ℕ) : PolyComputes (validCands depth s) := by
  unfold validCands
  exact after validM_computes ((discardPrefix_computes.pair eK_computes).pair
    (after (rawM_computes depth s) extractPrefix_computes))

/-- On `pairBits (pairBits (pairBits (pairBits (Γ, kw), list), e), f)`: `exactW`. -/
noncomputable def exactM (depth s : ℕ) (x : List Bool) : List Bool :=
  if validCands depth s x = [] then ofFnM (fun _ => [false]) (pairBits ([], gU (eG x)))
  else padM (pairBits (pairBits (discardPrefix x, cheapM costPr (pairBits (eG x, validCands depth s x))),
    pairBits (eK x, gU (eG x))))

noncomputable def exactM_computes (depth s : ℕ) : PolyComputes (exactM depth s) := by
  have hV := validCands_computes depth s
  have h0 : PolyComputes (fun x => [decide (validCands depth s x = [])]) := after isEmpty_computes hV
  have hU := gU_computes eG_computes
  have h := h0.cond (after (ofFnM_computes (const_computes [false])) ((const_computes []).pair hU))
    (after padM_computes ((discardPrefix_computes.pair (after (cheapM_computes costPr_computes)
      (eG_computes.pair hV))).pair (eK_computes.pair hU)))
  unfold exactM
  simpa only [decide_eq_true_eq] using h

theorem exactM_spec (depth s : ℕ) (e u c kw f : List Bool) (xs : List (List Bool)) :
    exactM depth s (pairBits (pairBits (pairBits (pairBits (gam (distCtx e) u c, kw),
      WordList.encode xs), e), f)) =
      exactW u.length (fun a b => ratOf (distAt e a b)) c f (value kw) depth s (ansOf xs) e := by
  have hV : validCands depth s (pairBits (pairBits (pairBits (pairBits (gam (distCtx e) u c, kw),
      WordList.encode xs), e), f)) = WordList.encode ((rawW u.length (fun a b => ratOf (distAt e a b))
        c (value kw) depth s (ansOf xs) e).filter (validW f (value kw))) := by
    simp only [validCands, eK, rK, extractPrefix_pairBits, discardPrefix_pairBits]
    rw [rawM_spec, validM_spec]
  have hG : eG (pairBits (pairBits (pairBits (pairBits (gam (distCtx e) u c, kw),
      WordList.encode xs), e), f)) = gam (distCtx e) u c := by
    simp only [eG, rG, extractPrefix_pairBits]
  have hK : eK (pairBits (pairBits (pairBits (pairBits (gam (distCtx e) u c, kw),
      WordList.encode xs), e), f)) = kw := by
    simp only [eK, rK, extractPrefix_pairBits, discardPrefix_pairBits]
  rw [exactM, hV, hG, hK, gU_gam, discardPrefix_pairBits, exactW]
  cases (rawW u.length (fun a b => ratOf (distAt e a b)) c (value kw) depth s (ansOf xs) e).filter
    (validW f (value kw)) with
  | nil =>
    simp only [encode_eq_nil, ↓reduceIte, cheapW]
    exact ofFnM_spec _ _ _ _ (fun _ _ => rfl)
  | cons a l =>
    have hc := cheapM_spec id costPr (costW (fun a b => ratOf (distAt e a b)) c) (gam (distCtx e) u c)
      a l (fun S _ => costPr_spec e u c S)
    rw [List.map_id] at hc
    simp only [encode_eq_nil, reduceCtorEq, ↓reduceIte]
    rw [hc, padM_spec, cheapW_cons]
    rfl

/-! ## Reading the input -/

theorem length_le_listWord : ∀ ws : List (List Bool), ws.length ≤ (listWord ws).length
  | [] => le_refl _
  | w :: ws => by
    have ih := length_le_listWord ws
    simp only [listWord, pairWord, List.length_cons, List.length_append]
    omega

theorem itemsFuel_listWord : ∀ (ws : List (List Bool)) (m : ℕ), ws.length ≤ m →
    itemsFuel m (listWord ws) = ws
  | [], m, _ => by cases m <;> rfl
  | w :: ws, m, h => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp only [List.length_cons] at h; omega⟩
    rw [listWord, itemsFuel, firstWord_pairWord, restWord_pairWord,
      itemsFuel_listWord ws m (by simp only [List.length_cons] at h; omega)]

theorem itemsW_listWord (ws : List (List Bool)) : itemsW (listWord ws) = ws :=
  itemsFuel_listWord ws _ (length_le_listWord ws)

/-- The instance context of a query code `q`, followed by the input list `x`. -/
noncomputable def finCtx (q x : List Bool) : List Bool :=
  pairBits (pairBits (pairBits (pairBits (pairBits (distCtx (extractPrefix q),
      pairBits (discardPrefix q, UnaryTake.takeWords (pairBits (discardPrefix q,
        discardPrefix (discardPrefix (extractPrefix q)))))),
    extractPrefix (discardPrefix (extractPrefix q))), x), extractPrefix q),
    UnaryTake.takeWords (pairBits (discardPrefix q, dropWords (pairBits (discardPrefix q,
      discardPrefix (discardPrefix (extractPrefix q)))))))

noncomputable def finCtx_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => finCtx (f x) (g x)) := by
  have he := after extractPrefix_computes hf
  have hu := after discardPrefix_computes hf
  have hb := after discardPrefix_computes (after discardPrefix_computes he)
  have hc := after UnaryTake.takeWords_computes (hu.pair hb)
  have hk := after extractPrefix_computes (after discardPrefix_computes he)
  have hF := after UnaryTake.takeWords_computes (hu.pair (dropWords_computes hu hb))
  unfold finCtx
  exact ((((((after distCtx_computes he).pair (hu.pair hc)).pair hk).pair hg).pair he).pair hF)

/-- **The finishing machine.** On the word list of the coded answers, read the instance from the
first query code and run the exact-budget machine. -/
noncomputable def finM (t c : ℕ) (x : List Bool) : List Bool :=
  exactM t c (finCtx (extractPrefix (WordList.head x)) x)

noncomputable def finM_computes (t c : ℕ) : PolyComputes (finM t c) := by
  unfold finM
  exact after (exactM_computes t c)
    (finCtx_computes (after extractPrefix_computes WordList.head_computes) id_computes)

theorem head_encode (L : List (List Bool)) :
    extractPrefix (WordList.head (WordList.encode L)) = firstWord (L.head?.getD []) := by
  cases L with
  | nil =>
    rw [extractPrefix_eq]
    rfl
  | cons a l => rw [head_encode_cons, extractPrefix_eq]; rfl

/-- **Identification of the finishing machine.** On every word list, the machine writes the
same-source finishing word of the list. -/
theorem finM_spec (t c : ℕ) (L : List (List Bool)) :
    finM t c (WordList.encode L) = finishWord t c (listWord L) := by
  have hc : ∀ q : List Bool, UnaryTake.takeWords (pairBits (discardPrefix q,
      discardPrefix (discardPrefix (extractPrefix q)))) = clientWord q := by
    intro q
    simp only [clientWord, takeWords_eq, pairBits_eq, extractPrefix_eq, discardPrefix_eq,
      restrictionWord, bodyWord, metricWord]
  have hf : ∀ q : List Bool, UnaryTake.takeWords (pairBits (discardPrefix q, dropWords (pairBits
      (discardPrefix q, discardPrefix (discardPrefix (extractPrefix q)))))) = facilityWord q := by
    intro q
    simp only [facilityWord, takeWords_eq, dropWords_eq, pairBits_eq, extractPrefix_eq,
      discardPrefix_eq, restrictionWord, bodyWord, metricWord]
  have hk : ∀ q : List Bool, extractPrefix (discardPrefix (extractPrefix q)) = budgetWord q := by
    intro q
    simp only [budgetWord, extractPrefix_eq, discardPrefix_eq, metricWord]
  have he : ∀ q : List Bool, extractPrefix q = metricWord q := by
    intro q; rw [extractPrefix_eq]; rfl
  have hu : ∀ q : List Bool, discardPrefix q = restrictionWord q := by
    intro q; rw [discardPrefix_eq]; rfl
  have hx := exactM_spec t c (metricWord (firstWord (L.head?.getD [])))
    (restrictionWord (firstWord (L.head?.getD []))) (clientWord (firstWord (L.head?.getD [])))
    (budgetWord (firstWord (L.head?.getD []))) (facilityWord (firstWord (L.head?.getD []))) L
  rw [gam] at hx
  rw [finM, head_encode, finCtx, hc, hf, hk, he, hu, hx, value_eq]
  unfold finishWord
  rw [itemsW_listWord]
  rfl

/-- The finishing map of the sampler frame: on the coded answers `xs`, the machine reads the word
list of their pairs. -/
theorem finM_pairs (t c : ℕ) (xs : List (List Bool × List Bool)) :
    finM t c (WordList.encode (xs.map pairBits)) =
      finishWord t c (listWord (xs.map (fun p => pairWord p.1 p.2))) := by
  rw [finM_spec]
  congr 2

#print axioms rawM_spec
#print axioms exactM_spec
#print axioms itemsW_listWord
#print axioms finM_computes
#print axioms finM_spec
#print axioms finM_pairs

/-! ## Totality: decoding an arbitrary input word -/

/-- The unread rest of the input after `m` decoding steps of `itemsFuel`. -/
def remFuel : ℕ → List Bool → List Bool
  | 0, x => x
  | m + 1, true :: rest => remFuel m (restWord rest)
  | _ + 1, _ => []

theorem remFuel_nil : ∀ m : ℕ, remFuel m [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem itemsFuel_nil : ∀ m : ℕ, itemsFuel m [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem firstRest_length : ∀ r : List Bool, 2 * (firstWord r).length + (restWord r).length ≤ r.length
  | true :: _ :: bits => by
    have := firstRest_length bits
    simp only [firstWord, restWord, List.length_cons]
    omega
  | [true] => by simp [firstWord, restWord]
  | false :: bits => by simp [firstWord, restWord]
  | [] => by simp [firstWord, restWord]

/-- One decoding step: the state pairs the unread input with the reversed list of the words read. -/
noncomputable def readStep (s : List Bool) : List Bool :=
  if hdB (extractPrefix s) then
    pairBits (discardPrefix (List.tail (extractPrefix s)),
      WordList.cons (extractPrefix (List.tail (extractPrefix s))) (discardPrefix s))
  else pairBits ([], discardPrefix s)

noncomputable def readStep_computes : PolyComputes readStep := by
  have ht := after tail_computes extractPrefix_computes
  have h := (hdB_computes extractPrefix_computes).cond
    ((after discardPrefix_computes ht).pair (WordList.cons_computes (after extractPrefix_computes ht)
      discardPrefix_computes))
    ((const_computes []).pair discardPrefix_computes)
  unfold readStep
  exact h

theorem readStep_iterate : ∀ (j : ℕ) (x : List Bool) (acc : List (List Bool)),
    readStep^[j] (pairBits (x, WordList.encode acc)) =
      pairBits (remFuel j x, WordList.encode ((itemsFuel j x).reverse ++ acc))
  | 0, x, acc => rfl
  | j + 1, x, acc => by
    rw [Function.iterate_succ_apply]
    match x with
    | true :: r =>
      have hs : readStep (pairBits (true :: r, WordList.encode acc)) =
          pairBits (restWord r, WordList.encode (firstWord r :: acc)) := by
        simp only [readStep, extractPrefix_pairBits, discardPrefix_pairBits, hdB, List.head?_cons,
          Option.getD_some, ↓reduceIte, List.tail_cons]
        rw [extractPrefix_eq, discardPrefix_eq]
        rfl
      rw [hs, readStep_iterate j (restWord r) (firstWord r :: acc)]
      simp only [remFuel, itemsFuel, List.reverse_cons, List.append_assoc, List.singleton_append]
    | false :: r =>
      have hs : readStep (pairBits (false :: r, WordList.encode acc)) =
          pairBits ([], WordList.encode acc) := by
        simp only [readStep, extractPrefix_pairBits, discardPrefix_pairBits, hdB, List.head?_cons,
          Option.getD_some, Bool.false_eq_true, ↓reduceIte]
      rw [hs, readStep_iterate j [] acc, remFuel_nil, itemsFuel_nil]
      rfl
    | [] =>
      have hs : readStep (pairBits ([], WordList.encode acc)) = pairBits ([], WordList.encode acc) := by
        simp only [readStep, extractPrefix_pairBits, discardPrefix_pairBits, hdB, List.head?_nil,
          Option.getD_none, Bool.false_eq_true, ↓reduceIte]
      rw [hs, readStep_iterate j [] acc, remFuel_nil, itemsFuel_nil, remFuel_nil, itemsFuel_nil]

theorem readFuel_length : ∀ (j : ℕ) (x : List Bool),
    2 * (remFuel j x).length + (WordList.encode (itemsFuel j x)).length ≤ 2 * x.length
  | 0, x => by simp [remFuel, itemsFuel, WordList.encode]
  | j + 1, true :: r => by
    have h1 := readFuel_length j (restWord r)
    have h2 := firstRest_length r
    simp only [remFuel, itemsFuel, WordList.encode, WordList.length_cons, List.length_cons]
    omega
  | j + 1, false :: r => by simp [remFuel, itemsFuel, WordList.encode]
  | j + 1, [] => by simp [remFuel, itemsFuel, WordList.encode]

theorem itemsFuel_stable : ∀ (m m' : ℕ) (x : List Bool), x.length ≤ m → x.length ≤ m' →
    itemsFuel m x = itemsFuel m' x
  | 0, m', x, h, _ => by
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [itemsFuel_nil, itemsFuel_nil]
  | m + 1, m', x, h, h' => by
    match x, m' with
    | [], m' => rw [itemsFuel_nil, itemsFuel_nil]
    | false :: r, 0 => simp at h'
    | false :: r, m' + 1 => rfl
    | true :: r, 0 => simp at h'
    | true :: r, m' + 1 =>
      have := firstRest_length r
      simp only [List.length_cons] at h h'
      rw [itemsFuel, itemsFuel, itemsFuel_stable m m' (restWord r) (by omega) (by omega)]

/-- **The input decoder**: the word list of the words of `itemsW x`. -/
noncomputable def normM (x : List Bool) : List Bool :=
  WordList.reverse (discardPrefix (BoundedIteration.polynomialRun readStep Polynomial.X Polynomial.X
    (pairBits (x, []))))

noncomputable def normM_computes : PolyComputes normM := by
  unfold normM
  exact after WordList.reverse_computes (after discardPrefix_computes
    (after (BoundedIteration.polynomialRun_computes readStep_computes Polynomial.X Polynomial.X)
      (id_computes.pair (const_computes []))))

theorem normM_spec (x : List Bool) : normM x = WordList.encode (itemsW x) := by
  have h0 : ∀ j, readStep^[j] (pairBits (x, [])) =
      pairBits (remFuel j x, WordList.encode (itemsFuel j x).reverse) := by
    intro j
    have := readStep_iterate j x []
    rw [List.append_nil] at this
    exact this
  unfold normM
  rw [BoundedIteration.polynomialRun_eq, Polynomial.eval_X, h0, discardPrefix_pairBits,
    WordList.reverse_encode, List.reverse_reverse, itemsW]
  · apply congrArg WordList.encode
    apply itemsFuel_stable
    · simp only [pairBits_length, List.length_nil]
      omega
    · exact le_refl _
  · intro j _
    rw [h0, Polynomial.eval_X]
    have h1 := readFuel_length j x
    have h2 := WordList.length_encode_reverse (itemsFuel j x)
    simp only [pairBits_length, List.length_nil]
    omega

/-- The finishing word depends on its input only through the decoded word list. -/
theorem finishWord_items (t c : ℕ) (x : List Bool) :
    finishWord t c x = finishWord t c (listWord (itemsW x)) := by
  unfold finishWord
  rw [itemsW_listWord]

/-- **The finishing word is polynomial-time computable**, on every input word. -/
noncomputable def finishWord_computes (t c : ℕ) : PolyComputes (finishWord t c) := by
  have h := after (finM_computes t c) normM_computes
  convert h using 1
  funext x
  rw [normM_spec, finM_spec, finishWord_items]

/-- The machine `finM` after the decoder is the finishing word. -/
theorem finM_normM (t c : ℕ) (x : List Bool) : finM t c (normM x) = finishWord t c x := by
  rw [normM_spec, finM_spec, ← finishWord_items]

#print axioms readStep_iterate
#print axioms normM_spec
#print axioms finishWord_computes
#print axioms finM_normM

end KMeansRuntime.Finish
