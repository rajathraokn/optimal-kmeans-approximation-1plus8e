import ClaudeHardSource
import ClaudeFieldContext

/-!
# Machines for the sampler's hard test and empty answer on the restricted input

OpenAI's pinned Lean 4.34.1 only. On each query word `g`, the sampler (`samplerRun` of
`ClaudeSamplerMachine`, `samplerRun_frame_segment` of `ClaudeAnswerCompose`) runs a hard test
`hardB (pairBits (ctxM e, g))` and an easy answer `easyM (pairBits (ctxM e, g))`. Here `ctxM` is the
identity and the query words are the restricted inputs
`restrictedInput T G = pairBits (T.encode, mask G)` of `ClaudeQueryWord`. The same-source
specification is `ClaudeHardSource`: `hardMask` and `emptyMask`. On Lean 4.20.1, `ClaudeHardBridge`
proves that `hardMask k (mask C) (mask F) (mask G)` decides `HardRestriction C F k G` and that
`emptyMask n` is the mask of the empty set.

* `facilitiesOf w`: the facility mask of the instance, the second block of `n` bits of the body of
  the metric word, where `n` is the length of the restriction mask (`facilitiesOf_restricted`).
* `kOf w`: the budget `k` in binary, the second framed number of the metric word
  (`kOf_restricted`).
* `countBits_computes`: the number of set bits of a word, in binary. The count is at most the
  length of the word, so it can pass through unary.
* `subsetMask_computes`: the inclusion test `subsetMask` on any two words.
* `hardOf w`: `hardMask` of the budget, the client mask, the facility mask and the restriction mask
  read from `w`. Both counts are compared with `k` in binary (`NatOps.le`), so `k` is never
  written in unary. `hardOf_restricted`: on `restrictedInput T G` it is
  `hardMask T.k (mask T.clients) (mask T.facilities) (mask G)`.
* `easyOf w`: `emptyMask` of the length of the restriction mask (`easyOf_restricted`).
* `hardB`, `easyM`: the sampler's hard test and easy answer for `ctxM := id`. They read the query
  word as the second component of `pairBits (e, g)` (`hardB_query`, `easyM_query`).
-/

namespace KMeansRuntime.Hard
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansLP.QueryInput KMeansLP.FieldMachines

/-! ## Boolean operations on one-bit words -/

private noncomputable def andB {p q : List Bool → Bool} (hp : PolyComputes (fun x => [p x]))
    (hq : PolyComputes (fun x => [q x])) : PolyComputes (fun x => [p x && q x]) := by
  have h := hp.cond hq (const_computes [false])
  convert h using 1
  funext x
  cases p x <;> rfl

private noncomputable def notB {p : List Bool → Bool} (hp : PolyComputes (fun x => [p x])) :
    PolyComputes (fun x => [!p x]) := by
  have h := hp.cond (const_computes [false]) (const_computes [true])
  convert h using 1
  funext x
  cases p x <;> rfl

private theorem copies_false (n : ℕ) :
    RepeatedAppend.copies n [false] = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [RepeatedAppend.copies, ih, List.replicate_succ']

/-! ## The number of set bits, in binary -/

/-- Rewrites one bit `pairBits ([], [b])`, as passed by `mapWith`: `[true]` if `b` is set, the
empty word otherwise. -/
def oneIfSet (z : List Bool) : List Bool := if hdB (discardPrefix z) = true then [true] else []

private noncomputable def oneIfSet_computes : PolyComputes oneIfSet := by
  have h := (hdB_computes discardPrefix_computes).cond (const_computes [true]) (const_computes [])
  exact h

private theorem oneIfSet_bit (b : Bool) :
    oneIfSet (pairBits ([], [b])) = if b = true then [true] else [] := by
  simp only [oneIfSet, discardPrefix_pairBits, hdB, List.head?_cons, Option.getD_some]

private theorem length_ones (bs : List Bool) :
    ((bs.map fun b => [b]).map fun w => oneIfSet (pairBits ([], w))).flatten.length =
      countMask bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.map_cons, List.flatten_cons, List.length_append, ih, oneIfSet_bit]
    cases b
    · simp [countMask]
    · simp [countMask]
      omega

private theorem countWord_eq (bs : List Bool) :
    UnaryResources.lengthBits (concatWords (WordList.mapWith oneIfSet (pairBits ([], explode bs)))) =
      (countMask bs).bits := by
  rw [explode_eq, WordList.mapWith_encode, concatWords_encode, UnaryResources.lengthBits_eq,
    length_ones]

/-- The number of set bits of a word, in binary. The machine writes one `true` per set bit, at most
the length of the word, and converts that unary count to binary. -/
noncomputable def countBits_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => (countMask (f x)).bits) := by
  have h := (concatWords_computes (((const_computes []).pair (explode_computes hf)).comp
    (WordList.mapWith_computes oneIfSet_computes))).comp UnaryResources.lengthBits_computes
  simp only [Function.comp_def] at h
  convert h using 1
  funext x
  rw [countWord_eq]

/-! ## The inclusion test -/

/-- Rewrites one zipped pair `pairBits ([], pairBits ([x], [y]))`, as passed by `mapWith`:
`[true]` if `x` is set and `y` is not, the empty word otherwise. -/
def violation (z : List Bool) : List Bool :=
  if (hdB (extractPrefix (discardPrefix z)) && !hdB (discardPrefix (discardPrefix z))) = true then
    [true] else []

private noncomputable def violation_computes : PolyComputes violation := by
  have h := (andB (hdB_computes (discardPrefix_computes.comp extractPrefix_computes))
    (notB (hdB_computes (discardPrefix_computes.comp discardPrefix_computes)))).cond
    (const_computes [true]) (const_computes [])
  simp only [Function.comp_def] at h
  exact h

private theorem violation_pair (x y : Bool) :
    violation (pairBits ([], pairBits ([x], [y]))) = if (x && !y) = true then [true] else [] := by
  simp only [violation, discardPrefix_pairBits, extractPrefix_pairBits, hdB, List.head?_cons,
    Option.getD_some]

private theorem violation_words (a c : List Bool) :
    (((a.map fun b => [b]).zip (c.map fun b => [b])).map pairBits).map
        (fun w => violation (pairBits ([], w))) =
      (a.zip c).map fun p => if (p.1 && !p.2) = true then [true] else [] := by
  rw [List.zip_map, List.map_map, List.map_map]
  apply List.map_congr_left
  rintro ⟨x, y⟩ _
  exact violation_pair x y

private theorem flatten_violations (ps : List (Bool × Bool)) :
    decide ((ps.map fun p => if (p.1 && !p.2) = true then [true] else ([] : List Bool)).flatten =
      []) = ps.all fun p => !p.1 || p.2 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    rw [List.map_cons, List.flatten_cons, List.all_cons, ← ih]
    cases x <;> cases y <;> simp

/-- The inclusion test on the bits of `a` zipped with `b` padded by unset bits. -/
private theorem subsetMask_zip (a b : List Bool) (m : ℕ) (hm : a.length ≤ b.length + m) :
    subsetMask a b = (a.zip (b ++ List.replicate m false)).all fun p => !p.1 || p.2 := by
  induction a generalizing b m with
  | nil => simp [subsetMask]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hm
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [subsetMask, ih [] m (by simp only [List.length_nil]; omega)]
      simp [List.replicate_succ]
    | cons y ys =>
      simp only [List.length_cons] at hm
      rw [subsetMask, ih ys m (by omega)]
      simp

private theorem subsetMask_word (a b : List Bool) :
    subsetMask a b = decide (concatWords (WordList.mapWith violation (pairBits ([],
      WordList.Zip.run (pairBits (explode a,
        explode (b ++ RepeatedAppend.copies a.length [false])))))) = []) := by
  rw [explode_eq, explode_eq, WordList.Zip.run_encode, WordList.mapWith_encode, concatWords_encode,
    violation_words, copies_false, flatten_violations]
  exact subsetMask_zip a b a.length (Nat.le_add_left _ _)

/-- The inclusion test `subsetMask` on any two words. -/
noncomputable def subsetMask_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => [subsetMask (f x) (g x)]) := by
  have hp := explode_computes (hg.append (UnaryResources.copy_computes hf (const_computes [false])))
  have hz := ((explode_computes hf).pair hp).comp WordList.Zip.run_computes
  have hv := concatWords_computes (((const_computes []).pair hz).comp
    (WordList.mapWith_computes violation_computes))
  have h := hv.comp isEmpty_computes
  simp only [Function.comp_def] at h
  convert h using 1
  funext x
  rw [subsetMask_word]

/-! ## The fields of the instance read from the restricted input -/

/-- The budget `k` in binary: the second framed number of the metric word. -/
def kOf (w : List Bool) : List Bool := extractPrefix (discardPrefix (metricOf w))

/-- The facility mask of the instance: the second block of `n` bits of the body of the metric
word, where `n` is the length of the restriction mask. -/
def facilitiesOf (w : List Bool) : List Bool :=
  UnaryTake.takeWords (pairBits (facMaskOf w, dropWords (pairBits (facMaskOf w, bodyOf w))))

noncomputable def kOf_computes : PolyComputes kOf := by
  have h := (metricOf_computes.comp discardPrefix_computes).comp extractPrefix_computes
  simp only [Function.comp_def] at h
  exact h

noncomputable def facilitiesOf_computes : PolyComputes facilitiesOf := by
  have hb := (metricOf_computes.comp discardPrefix_computes).comp discardPrefix_computes
  have h := (facMaskOf_computes.pair (dropWords_computes facMaskOf_computes hb)).comp
    UnaryTake.takeWords_computes
  simp only [Function.comp_def] at h
  exact h

theorem kOf_restricted (T : Table) (F : Finset (Fin T.n)) :
    kOf (restrictedInput T F) = T.k.bits := by
  rw [kOf, metricOf_restricted, Table.encode_bits, discardPrefix_pairBits, extractPrefix_pairBits]

private theorem bodyOf_restricted' (T : Table) (F : Finset (Fin T.n)) :
    bodyOf (restrictedInput T F) =
      mask T.clients ++ mask T.facilities ++ (T.matrix.map rowEncoding).flatten := by
  rw [bodyOf, metricOf_restricted, Table.encode_bits, discardPrefix_pairBits,
    discardPrefix_pairBits]

/-- **The facility mask of the instance**, read from the restricted input. -/
theorem facilitiesOf_restricted (T : Table) (F : Finset (Fin T.n)) :
    facilitiesOf (restrictedInput T F) = mask T.facilities := by
  rw [facilitiesOf, UnaryTake.takeWords, extractPrefix_pairBits, discardPrefix_pairBits, dropWords,
    extractPrefix_pairBits, discardPrefix_pairBits, bodyOf_restricted', facMaskOf_restricted,
    mask_length, List.append_assoc, List.drop_left' (mask_length T.clients)]
  exact List.take_left' (mask_length T.facilities)

/-! ## The hard test -/

/-- The hard test read from a word: `hardMask` of the budget, the client mask, the facility mask
and the restriction mask. -/
def hardOf (w : List Bool) : Bool :=
  hardMask (value (kOf w)) (clientMaskOf w) (facilitiesOf w) (facMaskOf w)

/-- The machine of the hard test: the two inclusion tests on the masks, and the two comparisons of
a count of set bits with the budget `k`, all in binary. -/
noncomputable def hardOf_computes : PolyComputes (fun w => [hardOf w]) := by
  have s1 := subsetMask_computes facMaskOf_computes facilitiesOf_computes
  have s2 : PolyComputes (fun w => [decide (value (kOf w) < countMask (facMaskOf w))]) := by
    simpa only [value_bits, ← decide_not, not_le] using
      notB (NatOps.le (countBits_computes facMaskOf_computes) kOf_computes)
  have s3 := subsetMask_computes clientMaskOf_computes facMaskOf_computes
  have s4 : PolyComputes (fun w => [decide (countMask (clientMaskOf w) ≤ value (kOf w))]) := by
    simpa only [value_bits] using NatOps.le (countBits_computes clientMaskOf_computes) kOf_computes
  have h := andB (andB s1 s2) (notB (andB s3 s4))
  exact h

/-- **The hard test on the restricted input** is the same-source `hardMask` of the table's budget,
client mask and facility mask and of the restriction mask. -/
theorem hardOf_restricted (T : Table) (G : Finset (Fin T.n)) :
    hardOf (restrictedInput T G) = hardMask T.k (mask T.clients) (mask T.facilities) (mask G) := by
  rw [hardOf, kOf_restricted, value_bits, clientMaskOf_restricted, facilitiesOf_restricted,
    facMaskOf_restricted]

/-! ## The empty answer -/

/-- The easy answer read from a word: the empty mask of the length of the restriction mask. -/
def easyOf (w : List Bool) : List Bool := emptyMask (facMaskOf w).length

noncomputable def easyOf_computes : PolyComputes easyOf := by
  have h := UnaryResources.copy_computes facMaskOf_computes (const_computes [false])
  simp only [copies_false] at h
  exact h

/-- **The empty answer on the restricted input**. -/
theorem easyOf_restricted (T : Table) (G : Finset (Fin T.n)) :
    easyOf (restrictedInput T G) = emptyMask T.n := by
  rw [easyOf, facMaskOf_restricted, mask_length]

/-! ## The sampler's hard test and easy answer, for `ctxM := id` -/

/-- The sampler's hard test on `pairBits (e, g)`: the hard test of the query word `g`. -/
def hardB (y : List Bool) : Bool := hardOf (discardPrefix y)

/-- The sampler's easy answer on `pairBits (e, g)`: the empty answer of the query word `g`. -/
def easyM (y : List Bool) : List Bool := easyOf (discardPrefix y)

noncomputable def hardB_computes : PolyComputes (fun y => [hardB y]) := by
  have h := discardPrefix_computes.comp hardOf_computes
  simp only [Function.comp_def] at h
  exact h

noncomputable def easyM_computes : PolyComputes easyM := by
  have h := discardPrefix_computes.comp easyOf_computes
  simp only [Function.comp_def] at h
  exact h

/-- **The sampler's hard test on a query word** `restrictedInput T G`, for any instance word `e`. -/
theorem hardB_query (e : List Bool) (T : Table) (G : Finset (Fin T.n)) :
    hardB (pairBits (e, restrictedInput T G)) =
      hardMask T.k (mask T.clients) (mask T.facilities) (mask G) := by
  rw [hardB, discardPrefix_pairBits, hardOf_restricted]

/-- **The sampler's easy answer on a query word** `restrictedInput T G`, for any instance word
`e`. -/
theorem easyM_query (e : List Bool) (T : Table) (G : Finset (Fin T.n)) :
    easyM (pairBits (e, restrictedInput T G)) = emptyMask T.n := by
  rw [easyM, discardPrefix_pairBits, easyOf_restricted]

#print axioms andB
#print axioms notB
#print axioms copies_false
#print axioms oneIfSet
#print axioms oneIfSet_computes
#print axioms oneIfSet_bit
#print axioms length_ones
#print axioms countWord_eq
#print axioms countBits_computes
#print axioms violation
#print axioms violation_computes
#print axioms violation_pair
#print axioms violation_words
#print axioms flatten_violations
#print axioms subsetMask_zip
#print axioms subsetMask_word
#print axioms subsetMask_computes
#print axioms kOf
#print axioms facilitiesOf
#print axioms kOf_computes
#print axioms facilitiesOf_computes
#print axioms kOf_restricted
#print axioms bodyOf_restricted'
#print axioms facilitiesOf_restricted
#print axioms hardOf
#print axioms hardOf_computes
#print axioms hardOf_restricted
#print axioms easyOf
#print axioms easyOf_computes
#print axioms easyOf_restricted
#print axioms hardB
#print axioms easyM
#print axioms hardB_computes
#print axioms easyM_computes
#print axioms hardB_query
#print axioms easyM_query

end KMeansRuntime.Hard
