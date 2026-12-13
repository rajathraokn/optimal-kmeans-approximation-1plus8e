import OAI.Combinatorics.KMedianRecovery.Encoding.Encode3
import OAI.Combinatorics.KMedianRecovery.Encoding.Words

/-!
# Generic word machines for the query fields

OpenAI's pinned Lean 4.34.1 only. Polynomial-time machines, built from the upstream machine
library, for the list operations used by the field machines of the assignment query.

* `hdB_computes` and `eqB_computes`: the head bit of a word and word equality, as one-bit words.
* `concatWords`: the concatenation of the words of a word list (`concatWords_encode`).
* `streamWords`: reads a self-delimiting stream of items into a word list
  (`streamWords_encode`). `explode` is the instance that reads single bits.
* `lenUnary`: the length of a word list in unary.
* `tagMap`: prefixes every word of a word list with a fixed tag.
* `pairProduct`: the pairs of two word lists, in `List.product` order.
* `maskIndices`: the binary indices of the set bits of a bit list, in increasing order.
* `dropWords`: drops a unary number of bits.

Every machine is given in lifted form: from machines for the arguments to a machine for the
operation applied to them.
-/

namespace KMeansLP.FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic

/-! ## Bits and word equality -/

/-- The head bit of a word, `false` on the empty word. -/
def hdB (w : List Bool) : Bool := w.head?.getD false

/-- Word equality as a bit. -/
def eqB (u v : List Bool) : Bool := decide (u = v)

noncomputable def hdB_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => [hdB (f x)]) :=
  hf.comp head_computes

private theorem value_append_true_inj {u v : List Bool}
    (h : value (u ++ [true]) = value (v ++ [true])) : u = v := by
  have h1 := bits_value_append_true u
  have h2 := bits_value_append_true v
  rw [h] at h1
  exact List.append_cancel_right (h1.symm.trans h2)

private theorem eqB_spec (u v : List Bool) :
    [eqB u v] = if decide (value (u ++ [true]) ≤ value (v ++ [true])) = true then
      [decide (value (v ++ [true]) ≤ value (u ++ [true]))] else [false] := by
  have key : u = v ↔ value (u ++ [true]) ≤ value (v ++ [true]) ∧
      value (v ++ [true]) ≤ value (u ++ [true]) := by
    constructor
    · rintro rfl
      exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨h1, h2⟩
      exact value_append_true_inj (le_antisymm h1 h2)
  unfold eqB
  by_cases h1 : value (u ++ [true]) ≤ value (v ++ [true])
  · rw [ite_eq_left (decide_eq_true h1)]
    exact congrArg (fun b => [b]) (decide_eq_decide.mpr (key.trans (and_iff_right h1)))
  · rw [ite_eq_right (fun h => h1 (of_decide_eq_true h))]
    exact congrArg (fun b => [b]) (decide_eq_false (fun h => h1 (key.mp h).1))

noncomputable def eqB_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => [eqB (f x) (g x)]) := by
  have h1 := hf.append (const_computes [true])
  have h2 := hg.append (const_computes [true])
  have hh := (NatOps.le h1 h2).cond (NatOps.le h2 h1) (const_computes [false])
  convert hh using 1
  funext x
  exact eqB_spec (f x) (g x)

/-! ## Concatenation of a word list -/

/-- Fold step of `concatWords`: the accumulator followed by the next word. -/
def catOp (x : List Bool) : List Bool :=
  discardPrefix (discardPrefix x) ++ extractPrefix (discardPrefix x)

/-- The concatenation of the words of a word list. -/
noncomputable def concatWords (x : List Bool) : List Bool :=
  WordList.Fold.run catOp (4*Polynomial.X+4) (WordList.Fold.pack x [] [])

private noncomputable def catOp_computes : PolyComputes catOp :=
  (discardPrefix_computes.comp discardPrefix_computes).append
    (discardPrefix_computes.comp extractPrefix_computes)

noncomputable def concatWords_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => concatWords (f x)) := by
  exact (WordList.Fold.pack_computes hf (const_computes []) (const_computes [])).comp
    (WordList.Fold.run_computes catOp_computes (4*Polynomial.X+4))

private theorem fold_catOp (ctx : List Bool) (ws : List (List Bool)) (a : List Bool) :
    ws.foldl (WordList.Fold.operation catOp ctx) a = a ++ ws.flatten := by
  induction ws generalizing a with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    simp [WordList.Fold.operation, catOp]

theorem concatWords_encode (ws : List (List Bool)) :
    concatWords (WordList.encode ws) = ws.flatten := by
  unfold concatWords
  rw [WordList.Fold.run_encode catOp (4*Polynomial.X+4) [] [] ws (WordList.encode ws).length]
  · rw [fold_catOp, List.nil_append]
  · intro n
    rw [fold_catOp, List.nil_append, List.length_flatten]
    have h1 := WordList.length_encode_take ws n
    have h2 := WordList.length_encode (ws.take n)
    omega
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      WordList.Fold.length_pack, List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega

/-! ## Reading a self-delimiting stream -/

/-- One step of reading a stream: the state pairs the unread stream with the reversed word list
read so far. `hd` rewrites the next item, `tl` drops it. An empty stream is a fixed point. -/
def streamStep (hd tl : List Bool → List Bool) (s : List Bool) : List Bool :=
  if extractPrefix s = [] then s
  else pairBits (tl (extractPrefix s), WordList.cons (hd (extractPrefix s)) (discardPrefix s))

/-- Reads a self-delimiting stream into the word list of its rewritten items. -/
noncomputable def streamWords (hd tl : List Bool → List Bool) (x : List Bool) : List Bool :=
  WordList.reverse (discardPrefix (BoundedIteration.polynomialRun (streamStep hd tl)
    Polynomial.X (4*Polynomial.X+4) (pairBits (x, []))))

private noncomputable def streamStep_computes {hd tl : List Bool → List Bool}
    (hh : PolyComputes hd) (ht : PolyComputes tl) : PolyComputes (streamStep hd tl) := by
  have he := extractPrefix_computes.comp isEmpty_computes
  have hn := (extractPrefix_computes.comp ht).pair
    (WordList.cons_computes (extractPrefix_computes.comp hh) discardPrefix_computes)
  have hs := he.cond id_computes hn
  unfold streamStep
  simpa only [Function.comp_def, decide_eq_true_eq, id_eq] using hs

noncomputable def streamWords_computes {hd tl f : List Bool → List Bool} (hh : PolyComputes hd)
    (ht : PolyComputes tl) (hf : PolyComputes f) :
    PolyComputes (fun x => streamWords hd tl (f x)) := by
  exact (((hf.pair (const_computes [])).comp (BoundedIteration.polynomialRun_computes
    (streamStep_computes hh ht) Polynomial.X (4*Polynomial.X+4))).comp discardPrefix_computes).comp
    WordList.reverse_computes

private theorem streamStep_nil (hd tl : List Bool → List Bool) (acc : List Bool) :
    streamStep hd tl (pairBits ([], acc)) = pairBits ([], acc) := by
  rw [streamStep, extractPrefix_pairBits, ite_eq_left rfl]

private theorem streamStep_cons {α : Type*} (e h : α → List Bool)
    (hd tl : List Bool → List Bool)
    (hd_e : ∀ a rest, hd (e a ++ rest) = h a) (tl_e : ∀ a rest, tl (e a ++ rest) = rest)
    (ne : ∀ a, e a ≠ []) (a : α) (rest : List Bool) (acc : List (List Bool)) :
    streamStep hd tl (pairBits (e a ++ rest, WordList.encode acc)) =
      pairBits (rest, WordList.encode (h a :: acc)) := by
  have hne : e a ++ rest ≠ [] := fun he => ne a (List.append_eq_nil_iff.mp he).1
  rw [streamStep, extractPrefix_pairBits, ite_eq_right hne, discardPrefix_pairBits, hd_e, tl_e]
  rfl

private theorem streamStep_iterate {α : Type*} (e h : α → List Bool)
    (hd tl : List Bool → List Bool)
    (hd_e : ∀ a rest, hd (e a ++ rest) = h a) (tl_e : ∀ a rest, tl (e a ++ rest) = rest)
    (ne : ∀ a, e a ≠ []) (j : ℕ) (ys : List α) (acc : List (List Bool)) :
    (streamStep hd tl)^[j] (pairBits ((ys.map e).flatten, WordList.encode acc)) =
      pairBits (((ys.drop j).map e).flatten,
        WordList.encode (((ys.take j).map h).reverse ++ acc)) := by
  induction j generalizing ys acc with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases ys with
    | nil =>
      simp only [List.map_nil, List.flatten_nil, List.drop_nil, List.take_nil, List.reverse_nil,
        List.nil_append]
      rw [streamStep_nil]
      exact Function.iterate_fixed (streamStep_nil hd tl _) j
    | cons a ys =>
      rw [List.map_cons, List.flatten_cons, streamStep_cons e h hd tl hd_e tl_e ne, ih]
      simp only [List.drop_succ_cons, List.take_succ_cons, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append]

private theorem streamStep_iterate_nil {α : Type*} (e h : α → List Bool)
    (hd tl : List Bool → List Bool)
    (hd_e : ∀ a rest, hd (e a ++ rest) = h a) (tl_e : ∀ a rest, tl (e a ++ rest) = rest)
    (ne : ∀ a, e a ≠ []) (j : ℕ) (ys : List α) :
    (streamStep hd tl)^[j] (pairBits ((ys.map e).flatten, [])) =
      pairBits (((ys.drop j).map e).flatten, WordList.encode ((ys.take j).map h).reverse) := by
  have hj := streamStep_iterate e h hd tl hd_e tl_e ne j ys []
  rw [List.append_nil] at hj
  exact hj

private theorem length_le_flatten {α : Type*} (e : α → List Bool) (ne : ∀ a, e a ≠ [])
    (xs : List α) : xs.length ≤ (xs.map e).flatten.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := List.length_pos_iff.mpr (ne a)
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega

private theorem stream_length_bound {α : Type*} (e h : α → List Bool)
    (ne : ∀ a, e a ≠ []) (len : ∀ a, (h a).length ≤ (e a).length) (xs : List α) (j : ℕ) :
    2 * ((xs.drop j).map e).flatten.length + (WordList.encode ((xs.take j).map h)).length ≤
      4 * (xs.map e).flatten.length := by
  induction xs generalizing j with
  | nil => simp [WordList.encode]
  | cons a xs ih =>
    cases j with
    | zero =>
      simp only [List.drop_zero, List.take_zero, List.map_nil, WordList.encode, List.length_nil]
      omega
    | succ j =>
      have h1 := ih j
      have h2 := len a
      have h3 := List.length_pos_iff.mpr (ne a)
      simp only [List.drop_succ_cons, List.take_succ_cons, List.map_cons, List.flatten_cons,
        WordList.encode, WordList.length_cons, List.length_append]
      omega

/-- A stream of nonempty items `e a`, where `hd` reads the item `a` as `h a`, no longer than `e a`,
and `tl` drops it. -/
theorem streamWords_encode {α : Type*} (e h : α → List Bool) (hd tl : List Bool → List Bool)
    (hd_e : ∀ a rest, hd (e a ++ rest) = h a) (tl_e : ∀ a rest, tl (e a ++ rest) = rest)
    (ne : ∀ a, e a ≠ []) (len : ∀ a, (h a).length ≤ (e a).length) (xs : List α) :
    streamWords hd tl (xs.map e).flatten = WordList.encode (xs.map h) := by
  have hx := length_le_flatten e ne xs
  have hit := fun j => streamStep_iterate_nil e h hd tl hd_e tl_e ne j xs
  have hN : xs.length ≤ (pairBits ((xs.map e).flatten, [])).length := by
    simp only [pairBits_length, List.length_nil]
    omega
  unfold streamWords
  rw [BoundedIteration.polynomialRun_eq, Polynomial.eval_X, hit, List.drop_of_length_le hN,
    List.take_of_length_le hN]
  · simp only [discardPrefix_pairBits, WordList.reverse_encode, List.reverse_reverse]
  · intro j _
    rw [hit]
    have hb := stream_length_bound e h ne len xs j
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      pairBits_length, List.length_nil, WordList.length_encode_reverse]
    omega

/-- The word list of the single bits of a bit list. -/
noncomputable def explode (bs : List Bool) : List Bool := streamWords (fun x => [hdB x]) List.tail bs

noncomputable def explode_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => explode (f x)) := by
  exact streamWords_computes (hdB_computes id_computes) tail_computes hf

theorem explode_eq (bs : List Bool) : explode bs = WordList.encode (bs.map (fun b => [b])) := by
  have h := streamWords_encode (fun b : Bool => [b]) (fun b => [b]) (fun x => [hdB x]) List.tail
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => List.cons_ne_nil _ _) (fun _ => le_rfl) bs
  rw [← List.flatMap_def, List.flatMap_singleton'] at h
  exact h

/-! ## Unary length, tags and products -/

/-- The length of a word list in unary. -/
noncomputable def lenUnary (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith (fun _ => [true]) (pairBits ([], x)))

noncomputable def lenUnary_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => lenUnary (f x)) := by
  have h := concatWords_computes (((const_computes []).pair hf).comp
    (WordList.mapWith_computes (const_computes [true])))
  unfold lenUnary
  simpa only [Function.comp_def] using h

theorem lenUnary_encode (ws : List (List Bool)) :
    lenUnary (WordList.encode ws) = List.replicate ws.length true := by
  simp only [lenUnary, WordList.mapWith_encode, concatWords_encode, List.map_const',
    List.flatten_replicate_singleton]

/-- Prefixes every word of a word list with `tag`. -/
noncomputable def tagMap (tag x : List Bool) : List Bool :=
  WordList.mapWith (fun y => tag ++ discardPrefix y) (pairBits ([], x))

noncomputable def tagMap_computes (tag : List Bool) {f : List Bool → List Bool}
    (hf : PolyComputes f) : PolyComputes (fun x => tagMap tag (f x)) := by
  have h := ((const_computes []).pair hf).comp
    (WordList.mapWith_computes ((const_computes tag).append discardPrefix_computes))
  unfold tagMap
  simpa only [Function.comp_def] using h

theorem tagMap_encode (tag : List Bool) (ws : List (List Bool)) :
    tagMap tag (WordList.encode ws) = WordList.encode (ws.map (fun w => tag ++ w)) := by
  simp only [tagMap, WordList.mapWith_encode, discardPrefix_pairBits]

/-- The pairs of one word with every word of a list, as called by `mapWith`. -/
noncomputable def pairRow (y : List Bool) : List Bool :=
  WordList.mapWith id (pairBits (discardPrefix y, extractPrefix y))

/-- The pairs of two word lists, first list outermost. -/
noncomputable def pairProduct (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith pairRow (pairBits (discardPrefix x, extractPrefix x)))

private noncomputable def pairRow_computes : PolyComputes pairRow := by
  have h := (discardPrefix_computes.pair extractPrefix_computes).comp
    (WordList.mapWith_computes id_computes)
  unfold pairRow
  simpa only [Function.comp_def] using h

noncomputable def pairProduct_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => pairProduct (pairBits (f x, g x))) := by
  have h := concatWords_computes (((hf.pair hg).comp
    (discardPrefix_computes.pair extractPrefix_computes)).comp
    (WordList.mapWith_computes pairRow_computes))
  unfold pairProduct
  simpa only [Function.comp_def] using h

private theorem pairRow_pair (ys : List (List Bool)) (w : List Bool) :
    pairRow (pairBits (WordList.encode ys, w)) =
      WordList.encode (ys.map (fun v => pairBits (w, v))) := by
  simp only [pairRow, discardPrefix_pairBits, extractPrefix_pairBits, WordList.mapWith_encode,
    id_eq]

private theorem flatten_map_encode {γ : Type*} (F : γ → List (List Bool)) (l : List γ) :
    (l.map (fun p => WordList.encode (F p))).flatten = WordList.encode (l.map F).flatten := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.flatten_cons, ih, WordList.encode_append]

theorem pairProduct_encode (xs ys : List (List Bool)) :
    pairProduct (pairBits (WordList.encode xs, WordList.encode ys)) =
      WordList.encode ((xs.product ys).map pairBits) := by
  simp only [pairProduct, discardPrefix_pairBits, extractPrefix_pairBits, WordList.mapWith_encode,
    pairRow_pair, concatWords_encode, flatten_map_encode]
  congr 1
  rw [List.product, List.map_flatMap, List.flatMap_def]
  simp only [List.map_map]
  rfl

/-! ## Indices of a mask -/

/-- Keeps the index of a set bit, as called by `mapWith` on a zipped (index, bit) pair. -/
def selOp (y : List Bool) : List Bool :=
  if eqB (discardPrefix (discardPrefix y)) [true] then
    WordList.cons (extractPrefix (discardPrefix y)) []
  else []

/-- The binary indices of the set bits of a bit list, in increasing order. -/
noncomputable def maskIndices (bs : List Bool) : List Bool :=
  concatWords (WordList.mapWith selOp (pairBits ([],
    WordList.Zip.run (pairBits (WordList.Indices.run (explode bs), explode bs)))))

private noncomputable def selOp_computes : PolyComputes selOp := by
  exact (eqB_computes (discardPrefix_computes.comp discardPrefix_computes)
    (const_computes [true])).cond
    (WordList.cons_computes (discardPrefix_computes.comp extractPrefix_computes)
      (const_computes []))
    (const_computes [])

noncomputable def maskIndices_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => maskIndices (f x)) := by
  have he := explode_computes hf
  have hz := ((he.comp WordList.Indices.run_computes).pair he).comp WordList.Zip.run_computes
  have h := concatWords_computes (((const_computes []).pair hz).comp
    (WordList.mapWith_computes selOp_computes))
  unfold maskIndices
  simpa only [Function.comp_def] using h

private theorem selOp_pair (i : ℕ) (b : Bool) :
    selOp (pairBits ([], pairBits (i.bits, [b]))) =
      WordList.encode (if b then [i.bits] else []) := by
  simp only [selOp, discardPrefix_pairBits, extractPrefix_pairBits]
  cases b <;> rfl

private theorem flatten_zip_range {β : Type*} (g : ℕ → β) (bs : List Bool) :
    (((List.range bs.length).zip bs).map (fun p => if p.2 then [g p.1] else [])).flatten =
      ((List.range bs.length).filter (fun i => bs[i]?.getD false)).map g := by
  induction bs generalizing g with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons, List.map_cons,
      List.flatten_cons, List.zip_map_left, List.map_map, List.filter_cons, List.filter_map]
    have e1 : ((fun p : ℕ × Bool => if p.2 = true then [g p.1] else []) ∘
        Prod.map Nat.succ id) = (fun p => if p.2 = true then [(g ∘ Nat.succ) p.1] else []) :=
      rfl
    have e2 : ((fun i => (b :: bs)[i]?.getD false) ∘ Nat.succ) = (fun i => bs[i]?.getD false) :=
      rfl
    rw [e1, e2, ih, ← List.map_map]
    cases b <;> rfl

theorem maskIndices_eq (bs : List Bool) :
    maskIndices bs = WordList.encode
      (((List.range bs.length).filter (fun i => bs[i]?.getD false)).map Nat.bits) := by
  have hsel : (((((List.range bs.length).map Nat.bits).zip (bs.map (fun b => [b]))).map
      pairBits).map (fun w => selOp (pairBits ([], w)))) =
      ((List.range bs.length).zip bs).map
        (fun p => WordList.encode (if p.2 then [p.1.bits] else [])) := by
    rw [List.zip_map, List.map_map, List.map_map]
    apply List.map_congr_left
    rintro ⟨i, b⟩ _
    exact selOp_pair i b
  unfold maskIndices
  rw [explode_eq, WordList.Indices.run_encode, WordList.Zip.run_encode, WordList.mapWith_encode,
    concatWords_encode, List.length_map, hsel, flatten_map_encode, flatten_zip_range]

/-! ## Dropping a prefix -/

/-- Drops as many bits of the second component as the first component is long. -/
def dropWords (x : List Bool) : List Bool := (discardPrefix x).drop (extractPrefix x).length

private noncomputable def dropWords_machine : PolyComputes dropWords := by
  have hi := UnaryTake.pack_computes true extractPrefix_computes discardPrefix_computes
    (const_computes [])
  have hh := (hi.comp UnaryTake.loop_computes).comp UnaryTake.data_computes
  convert hh using 1
  funext x
  show dropWords x = UnaryTake.data (UnaryTake.next^[UnaryTake.rank
    (UnaryTake.pack true (extractPrefix x) (discardPrefix x) [])]
    (UnaryTake.pack true (extractPrefix x) (discardPrefix x) []))
  have hr : UnaryTake.rank (UnaryTake.pack true (extractPrefix x) (discardPrefix x) []) =
      (extractPrefix x).length + 1 := by
    rw [UnaryTake.rank, UnaryTake.head_pack, ite_eq_left rfl, UnaryTake.counter_pack]
  rw [hr, UnaryTake.loop_spec, UnaryTake.data_pack]
  rfl

noncomputable def dropWords_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => dropWords (pairBits (f x, g x))) := by
  exact (hf.pair hg).comp dropWords_machine

end KMeansLP.FieldMachines
