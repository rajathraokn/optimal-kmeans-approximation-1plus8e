import ClaudeGuessSource
import ClaudeHardWordBridge
import RandomQueries

/-!
# The query-list word of an instance

Project Lean 4.20.1. `ClaudeGuessSource` is compiled from the same source on this toolchain and
on OpenAI's pinned Lean 4.34.1, where `ClaudeGuessMachine` proves `PolyComputes (guessWord t)`.

* `guessList_eq`, `guessList_map`: the copy `guessList` is `KMeansBudget.guesses`, and it commutes
  with renaming the letters.
* `firstWord_encode`, `unaryN_encode`, `fullWord_encode`: on the instance word, `unaryN` is the
  mask of all sites, so `fullWord` is the query code of the full restriction.
* `facMask_encode`: the facility mask; `facList_eq`: the sorted facility indices.
* `itemsOf_encode`, `distAt_encode`: the items are the distances of the instance, row by row,
  and `distAt e a b` is the item of `I.d a b`.
* `itemLe_item`: `itemLe` compares the distances exactly.
* `maskOf_encode`: `maskOf` is the mask of `qRestricted I.d I.facilities w`.
* `guessWord_encode` (**first theorem**): on every instance and every depth `t`,
  `guessWord t I.encode` is the word list of the query codes of `queryList I.d I.facilities t`.
  No hypothesis: squareness of the distance table and `n ≤ |I.encode|` hold for every
  `MetricInput`.
-/

namespace KMeansRuntime.Guess
open KMeansRuntime.Format KMeansRuntime.Hard KMeansHistory

/-! ## The guesses -/

theorem guessList_eq {A : Type*} (alphabet : List A) (t : ℕ) :
    guessList alphabet t = KMeansBudget.guesses alphabet t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [guessList, KMeansBudget.guesses, ih]

theorem guessList_map {A B : Type*} (f : A → B) (alphabet : List A) (t : ℕ) :
    guessList (alphabet.map f) t = (guessList alphabet t).map (List.map f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [guessList, ih, List.map_cons, List.map_nil, List.flatMap_map, List.map_flatMap,
      List.map_map]
    rfl

theorem product_eq_pairList {A : Type*} (xs ys : List A) : xs ×ˢ ys = pairList xs ys := rfl

theorem pairList_map {A B : Type*} (f : A → B) (xs ys : List A) :
    pairList (xs.map f) (ys.map f) = (pairList xs ys).map (fun p => (f p.1, f p.2)) := by
  simp only [pairList, List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

#print axioms guessList_eq
#print axioms guessList_map
#print axioms product_eq_pairList
#print axioms pairList_map

/-! ## Reading the instance word -/

theorem firstWord_encode (I : MetricInput) :
    firstWord I.encode = Computability.encodeNat I.n := by
  rw [encode_pairWord, firstWord_pairWord]

theorem dim_encode (I : MetricInput) : bitsValue (firstWord I.encode) = I.n := by
  rw [firstWord_encode, bitsValue_encodeNat]

theorem n_le_encode (I : MetricInput) : I.n ≤ I.encode.length := by
  have h := (KMeansLP.QueryBridge.tableOf I).n_le_encode
  rw [KMeansLP.QueryBridge.encode_tableOf] at h
  exact h

private theorem flatten_units (n m : ℕ) :
    ((List.range m).map (fun i => if n ≤ i then ([] : List Bool) else [true])).flatten =
      List.replicate (min n m) true := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih]
    by_cases h : n ≤ m
    · simp [h, Nat.min_eq_left h, Nat.min_eq_left (Nat.le_succ_of_le h)]
    · have h1 : min n m = m := Nat.min_eq_right (by omega)
      have h2 : min n (m+1) = m+1 := Nat.min_eq_right (by omega)
      simp [h, h1, h2, List.replicate_succ']

theorem unaryN_encode (I : MetricInput) : unaryN I.encode = List.replicate I.n true := by
  rw [unaryN, dim_encode, flatten_units, Nat.min_eq_left (n_le_encode I)]

theorem mask_univ (n : ℕ) :
    KMeansLP.QueryInput.mask (Finset.univ : Finset (Fin n)) = List.replicate n true := by
  simp [KMeansLP.QueryInput.mask, List.ofFn_const]

/-- On the instance word, `fullWord` is the query code of the full restriction. -/
theorem fullWord_encode (I : MetricInput) : fullWord I.encode = queryCode I Finset.univ := by
  rw [fullWord, unaryN_encode, queryCode, mask_univ]

theorem body_code (I : MetricInput) (G : Finset (Fin I.n)) :
    bodyWord (queryCode I G) = KMeansLP.QueryInput.mask I.clients ++
      (KMeansLP.QueryInput.mask I.facilities ++
        ((KMeansLP.QueryBridge.tableOf I).matrix.map KMeansLP.QueryInput.rowEncoding).flatten) := by
  rw [bodyWord, metricWord, queryCode, firstWord_pairWord, encode_pairWord, restWord_pairWord,
    restWord_pairWord]

theorem restWord_code (I : MetricInput) (G : Finset (Fin I.n)) :
    restWord (queryCode I G) = KMeansLP.QueryInput.mask G := by
  rw [queryCode, restWord_pairWord]

/-- The facility mask read from the instance word. -/
theorem facMask_encode (I : MetricInput) :
    facMask I.encode = KMeansLP.QueryInput.mask I.facilities := by
  rw [facMask, fullWord_encode, facilityWord, restrictionWord, restWord_code, body_code, dropWord,
    takeWord, restWord_pairWord, firstWord_pairWord, restWord_pairWord, firstWord_pairWord,
    KMeansLP.QueryInput.mask_length,
    List.drop_left' (KMeansLP.QueryInput.mask_length I.clients)]
  exact List.take_left' (KMeansLP.QueryInput.mask_length I.facilities)

/-- The distance words read from the full query code. -/
theorem matrixWord_code (I : MetricInput) :
    matrixWord (queryCode I Finset.univ) =
      ((KMeansLP.QueryBridge.tableOf I).matrix.map KMeansLP.QueryInput.rowEncoding).flatten := by
  rw [matrixWord, dropWord, restWord_pairWord, firstWord_pairWord, body_code, restWord_code,
    ← List.append_assoc]
  exact List.drop_left' (by simp only [List.length_append, KMeansLP.QueryInput.mask_length])

#print axioms firstWord_encode
#print axioms dim_encode
#print axioms n_le_encode
#print axioms flatten_units
#print axioms unaryN_encode
#print axioms mask_univ
#print axioms fullWord_encode
#print axioms body_code
#print axioms restWord_code
#print axioms facMask_encode
#print axioms matrixWord_code

/-! ## The distance items -/

/-- The item of a distance `q`: OpenAI's binary rational of `q`, the sign and the magnitude of the
numerator paired with the denominator. -/
def itemOf (q : ℚ) : List Bool :=
  pairWord (decide (q.num < 0) :: Computability.encodeNat q.num.natAbs)
    (Computability.encodeNat q.den)

theorem ratWord_split (q : ℚ) (rest : List Bool) :
    KMeansLP.QueryInput.ratWord q ++ rest = decide (q.num < 0) ::
      pairWord (Computability.encodeNat q.num.natAbs)
        (pairWord (Computability.encodeNat q.den) rest) := by
  rw [KMeansLP.QueryInput.ratWord, pairWord_eq_frame, pairWord_eq_frame, ← queryFrame_eq]
  simp only [List.cons_append, List.append_assoc]

theorem ratHeadW_ratWord (q : ℚ) (rest : List Bool) :
    ratHeadW (KMeansLP.QueryInput.ratWord q ++ rest) = itemOf q := by
  rw [ratWord_split, ratHeadW]
  simp only [List.head?_cons, Option.getD_some, List.tail_cons, firstWord_pairWord,
    restWord_pairWord, itemOf]

theorem ratTailW_ratWord (q : ℚ) (rest : List Bool) :
    ratTailW (KMeansLP.QueryInput.ratWord q ++ rest) = rest := by
  rw [ratWord_split, ratTailW, List.tail_cons, restWord_pairWord, restWord_pairWord]

theorem ratItemsFuel_words (qs : List ℚ) (m : ℕ) (hm : qs.length ≤ m) :
    ratItemsFuel m (qs.map KMeansLP.QueryInput.ratWord).flatten = qs.map itemOf := by
  induction qs generalizing m with
  | nil => cases m <;> rfl
  | cons q qs ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp only [List.length_cons] at hm; omega⟩
    rw [List.map_cons, List.flatten_cons, ratWord_split, ratItemsFuel, ← ratWord_split,
      ratHeadW_ratWord, ratTailW_ratWord, ih m (by simp only [List.length_cons] at hm; omega),
      List.map_cons]

theorem length_le_words (qs : List ℚ) :
    qs.length ≤ ((qs.map KMeansLP.QueryInput.ratWord).flatten).length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      KMeansLP.QueryInput.ratWord]
    omega

theorem ratItems_words (qs : List ℚ) :
    ratItems (qs.map KMeansLP.QueryInput.ratWord).flatten = qs.map itemOf :=
  ratItemsFuel_words qs _ (by have := length_le_words qs; omega)

theorem matrix_flatten (M : List (List ℚ)) :
    (M.map KMeansLP.QueryInput.rowEncoding).flatten =
      (M.flatten.map KMeansLP.QueryInput.ratWord).flatten := by
  rw [List.map_flatten, List.flatten_flatten, List.map_map]
  rfl

/-- The items read from the instance word are the distances, row by row. -/
theorem itemsOf_encode (I : MetricInput) : itemsOf I.encode = I.matrix.flatten.map itemOf := by
  rw [itemsOf, fullWord_encode, matrixWord_code, matrix_flatten, ratItems_words]
  rfl

/-- Entry `n·j+i` of the flattened rows, all of length `n`, is entry `i` of row `j`. -/
private theorem flatten_getElem? {α : Type} (M : List (List α)) (n : ℕ)
    (hM : ∀ r ∈ M, r.length = n) (j i : ℕ) (hj : j < M.length) (hi : i < n) :
    M.flatten[n * j + i]? = (M[j]?.getD [])[i]? := by
  induction M generalizing j with
  | nil => simp at hj
  | cons r M ih =>
    have hr : r.length = n := hM r (by simp)
    cases j with
    | zero =>
      simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero,
        Option.getD_some]
      exact List.getElem?_append_left (by omega)
    | succ j =>
      have e : n * (j + 1) + i = r.length + (n * j + i) := by rw [hr, Nat.mul_succ]; omega
      rw [List.flatten_cons, e, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_cons_succ]
      exact ih (fun r' h' => hM r' (List.mem_cons_of_mem _ h')) j (by simpa using hj)

theorem matrix_getElem (I : MetricInput) (a : Fin I.n) (b : ℕ) (hb : b < I.n) :
    I.matrix.flatten[I.n * a.val + b]? = some (I.d a ⟨b, hb⟩) := by
  rw [flatten_getElem? I.matrix I.n (fun r hr => ?_) a.val b (by simp [MetricInput.matrix]) hb]
  · simp [MetricInput.matrix, List.getElem?_ofFn, hb]
  · simp only [MetricInput.matrix, List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    simp

/-- The distance read at a pair of sites is the item of their distance. -/
theorem distAt_encode (I : MetricInput) (a : Fin I.n) (b : ℕ) (hb : b < I.n) :
    distAt I.encode a.val b = itemOf (I.d a ⟨b, hb⟩) := by
  rw [distAt, dim_encode, itemsOf_encode, List.getElem?_map, matrix_getElem I a b hb]
  rfl

#print axioms ratWord_split
#print axioms ratHeadW_ratWord
#print axioms ratTailW_ratWord
#print axioms ratItemsFuel_words
#print axioms length_le_words
#print axioms ratItems_words
#print axioms matrix_flatten
#print axioms itemsOf_encode
#print axioms flatten_getElem?
#print axioms matrix_getElem
#print axioms distAt_encode

/-! ## Exact comparison of the distances -/

theorem signedValue_num (q : ℚ) :
    signedValue (decide (q.num < 0) :: Computability.encodeNat q.num.natAbs) = q.num := by
  rw [signedValue]
  simp only [List.head?_cons, Option.getD_some, List.tail_cons, bitsValue_encodeNat]
  by_cases h : q.num < 0
  · rw [if_pos (decide_eq_true h)]
    omega
  · rw [if_neg (fun e => h (of_decide_eq_true e))]
    omega

/-- `itemLe` compares the items of two rationals exactly. -/
theorem itemLe_item (q r : ℚ) : itemLe (itemOf q) (itemOf r) = decide (q ≤ r) := by
  rw [itemLe, itemOf, itemOf, firstWord_pairWord, firstWord_pairWord, restWord_pairWord,
    restWord_pairWord, signedValue_num, signedValue_num, bitsValue_encodeNat, bitsValue_encodeNat]
  exact decide_eq_decide.mpr (Rat.le_iff q r).symm

#print axioms signedValue_num
#print axioms itemLe_item

/-! ## The alphabet -/

/-- The facility indices read from the instance word are the sorted facilities. -/
theorem facList_sorted (I : MetricInput) (Fs : List (Fin I.n)) (hs : Fs.Pairwise (· < ·))
    (hm : ∀ x, x ∈ Fs ↔ x ∈ I.facilities) : facList I.encode = Fs.map Fin.val := by
  rw [facList, facMask_encode, KMeansLP.QueryInput.mask_length]
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_lt_range (n := I.n)).filter _
  · exact List.pairwise_map.mpr hs
  · intro a
    simp only [List.mem_filter, List.mem_range, List.mem_map, hm, KMeansLP.QueryInput.mask,
      List.getElem?_ofFn]
    constructor
    · rintro ⟨ha, hp⟩
      rw [dif_pos ha] at hp
      exact ⟨⟨a, ha⟩, by simpa using hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.isLt, ?_⟩
      rw [dif_pos x.isLt]
      simpa using hx

#print axioms facList_sorted

/-! ## The masks -/

/-- The mask computed for a guess is the mask of its restriction `qRestricted`. -/
theorem maskOf_encode (I : MetricInput) (w : List (Fin I.n × Fin I.n)) :
    maskOf I.encode (w.map (fun p => (p.1.val, p.2.val))) =
      KMeansLP.QueryInput.mask (qRestricted I.d I.facilities w) := by
  rw [maskOf, facMask_encode, KMeansLP.QueryInput.mask_length]
  apply List.ext_getElem
  · simp [KMeansLP.QueryInput.mask]
  · intro i h1 h2
    have hi : i < I.n := by simpa [KMeansLP.QueryInput.mask] using h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range, KMeansLP.QueryInput.mask,
      List.getElem_ofFn, List.all_map]
    have hd : ∀ p : Fin I.n × Fin I.n,
        itemLe (distAt I.encode p.1.val p.2.val) (distAt I.encode p.1.val i) =
          decide (I.d p.1 p.2 ≤ I.d p.1 ⟨i, hi⟩) := by
      intro p
      rw [distAt_encode I p.1 p.2.val p.2.isLt, distAt_encode I p.1 i hi, itemLe_item]
    simp only [Function.comp_def, hd, qRestricted, Finset.mem_filter]
    rw [Bool.eq_iff_iff]
    simp

#print axioms maskOf_encode

/-! ## The query list -/

/-- The query-list word for any sorted list of the facilities. -/
theorem guessWord_sorted (I : MetricInput) (t : ℕ) (Fs : List (Fin I.n))
    (hs : Fs.Pairwise (· < ·)) (hm : ∀ x, x ∈ Fs ↔ x ∈ I.facilities) :
    guessWord t I.encode = listWord (((KMeansBudget.guesses (Fs ×ˢ Fs) t).map
      (qRestricted I.d I.facilities)).map (queryCode I)) := by
  have ha : alphabetOf I.encode = (Fs ×ˢ Fs).map (fun p => (p.1.val, p.2.val)) := by
    rw [alphabetOf, facList_sorted I Fs hs hm, pairList_map, product_eq_pairList]
  rw [guessWord, ha, guessList_map, guessList_eq, List.map_map, List.map_map]
  apply congrArg listWord
  apply List.map_congr_left
  intro w _
  rw [Function.comp_apply, Function.comp_apply, maskOf_encode, queryCode]

/-- **The query-list word of an instance.** On every instance and for every depth `t`, the
same-source `guessWord t` maps the instance word to the word list of the query codes of the
project's query list `queryList I.d I.facilities t`. -/
theorem guessWord_encode (I : MetricInput) (t : ℕ) :
    guessWord t I.encode = listWord ((queryList I.d I.facilities t).map (queryCode I)) :=
  guessWord_sorted I t _ (Finset.sortedLT_sort _).pairwise (fun _ => Finset.mem_sort _)

#print axioms guessWord_sorted
#print axioms guessWord_encode

end KMeansRuntime.Guess
