import ClaudeFieldEntry

/-!
# Reading the restricted input

OpenAI's pinned Lean 4.34.1 only. Machines that read, from the input word
`restrictedInput T F = pairBits (T.encode, mask F)`, the metric word, the facility mask, the client
mask, and the context word of `ClaudeFieldEntry`: the scale `T.commonDen^2`, the budget `T.k`, the
dimension `T.n` and the distances. The distance words of `T.encode` are read by `streamWords`
into OpenAI's binary rationals, and the common denominator is OpenAI's `productWords` of their
denominators. `ctxOf_restricted` proves `CtxOK` for the table on every square table.
-/

namespace KMeansLP.FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansLP.QueryInput

/-- The metric word. -/
def metricOf (w : List Bool) : List Bool := extractPrefix w
/-- The facility mask of the restriction. -/
def facMaskOf (w : List Bool) : List Bool := discardPrefix w
/-- The metric word after the two framed numbers `n` and `k`: masks, then distances. -/
def bodyOf (w : List Bool) : List Bool := discardPrefix (discardPrefix (metricOf w))
/-- The client mask: the first `n` bits of the body, `n` being the facility mask length. -/
def clientMaskOf (w : List Bool) : List Bool := UnaryTake.takeWords (pairBits (facMaskOf w, bodyOf w))
/-- The distance words: the body without its first `2n` bits. -/
def matrixWordOf (w : List Bool) : List Bool := dropWords (pairBits (facMaskOf w ++ facMaskOf w, bodyOf w))

/-- Reads one distance word as OpenAI's binary rational: sign and magnitude, denominator. -/
def ratHead (x : List Bool) : List Bool :=
  pairBits (hdB x :: extractPrefix x.tail, extractPrefix (discardPrefix x.tail))
/-- Drops one distance word. -/
def ratTail (x : List Bool) : List Bool := discardPrefix (discardPrefix x.tail)

/-- The distances, row by row, as a word list of binary rationals. -/
noncomputable def flatOf (w : List Bool) : List Bool := streamWords ratHead ratTail (matrixWordOf w)

/-- The product of the denominators of all distances, in binary. -/
noncomputable def denOf (w : List Bool) : List Bool :=
  NaturalArray.productWords
    (WordList.mapWith (fun y => discardPrefix (discardPrefix y)) (pairBits ([], flatOf w)))

/-- The context word: the scale `denOf²`, the budget `k`, the dimension `n` and the distances. -/
noncomputable def ctxOf (w : List Bool) : List Bool :=
  pairBits (BinaryRational.encode ((value (denOf w) * value (denOf w) : ℕ) : ℚ),
    pairBits (BinaryRational.encode ((value (extractPrefix (discardPrefix (metricOf w))) : ℕ) : ℚ),
      pairBits (extractPrefix (metricOf w), flatOf w)))

noncomputable def metricOf_computes : PolyComputes metricOf := by
  exact extractPrefix_computes

noncomputable def facMaskOf_computes : PolyComputes facMaskOf := by
  exact discardPrefix_computes

/-! ### Machines for the intermediate words -/

private noncomputable def bodyOf_computes : PolyComputes bodyOf :=
  (metricOf_computes.comp discardPrefix_computes).comp discardPrefix_computes

private noncomputable def matrixWordOf_computes : PolyComputes matrixWordOf :=
  dropWords_computes (facMaskOf_computes.append facMaskOf_computes) bodyOf_computes

private noncomputable def ratHead_computes : PolyComputes ratHead :=
  ((hdB_computes id_computes).append (tail_computes.comp extractPrefix_computes)).pair
    ((tail_computes.comp discardPrefix_computes).comp extractPrefix_computes)

private noncomputable def ratTail_computes : PolyComputes ratTail :=
  (tail_computes.comp discardPrefix_computes).comp discardPrefix_computes

private noncomputable def flatOf_computes : PolyComputes flatOf :=
  streamWords_computes ratHead_computes ratTail_computes matrixWordOf_computes

private noncomputable def denOf_computes : PolyComputes denOf := by
  have hh := ((const_computes []).pair flatOf_computes).comp
    ((WordList.mapWith_computes (discardPrefix_computes.comp discardPrefix_computes)).comp
      NaturalArray.productWords_computes)
  simp only [Function.comp_def] at hh
  exact hh

noncomputable def clientMaskOf_computes : PolyComputes clientMaskOf := by
  exact (facMaskOf_computes.pair bodyOf_computes).comp UnaryTake.takeWords_computes

noncomputable def ctxOf_computes : PolyComputes ctxOf := by
  have hq := RatOps.nat (NatOps.mul denOf_computes denOf_computes)
  have hk := RatOps.nat ((metricOf_computes.comp discardPrefix_computes).comp extractPrefix_computes)
  have hh := hq.pair (hk.pair ((metricOf_computes.comp extractPrefix_computes).pair flatOf_computes))
  simp only [value_bits, Function.comp_def] at hh
  exact hh

theorem metricOf_restricted (T : Table) (F : Finset (Fin T.n)) :
    metricOf (restrictedInput T F) = T.encode := by
  exact extractPrefix_pairBits _ _

theorem facMaskOf_restricted (T : Table) (F : Finset (Fin T.n)) :
    facMaskOf (restrictedInput T F) = mask F := by
  exact discardPrefix_pairBits _ _

/-! ### The body of the metric word on a restricted input -/

private theorem bodyOf_restricted (T : Table) (F : Finset (Fin T.n)) :
    bodyOf (restrictedInput T F) =
      mask T.clients ++ mask T.facilities ++ (T.matrix.map rowEncoding).flatten := by
  rw [bodyOf, metricOf_restricted, Table.encode_bits, discardPrefix_pairBits,
    discardPrefix_pairBits]

theorem clientMaskOf_restricted (T : Table) (F : Finset (Fin T.n)) :
    clientMaskOf (restrictedInput T F) = mask T.clients := by
  rw [clientMaskOf, UnaryTake.takeWords, extractPrefix_pairBits, discardPrefix_pairBits,
    bodyOf_restricted, facMaskOf_restricted, mask_length, List.append_assoc]
  exact List.take_left' (mask_length _)

/-! ### The distance words -/

private theorem matrixWordOf_restricted (T : Table) (F : Finset (Fin T.n)) :
    matrixWordOf (restrictedInput T F) = (T.matrix.map rowEncoding).flatten := by
  rw [matrixWordOf, dropWords, extractPrefix_pairBits, discardPrefix_pairBits,
    bodyOf_restricted, facMaskOf_restricted]
  exact List.drop_left' (by simp only [List.length_append, mask_length])

private theorem matrix_flatten (M : List (List ℚ)) :
    (M.map rowEncoding).flatten = (M.flatten.map ratWord).flatten := by
  rw [List.map_flatten, List.flatten_flatten, List.map_map]
  rfl

private theorem ratHead_ratWord (q : ℚ) (rest : List Bool) :
    ratHead (ratWord q ++ rest) = BinaryRational.encode q := by
  rw [ratWord_append_bits]
  simp only [ratHead, hdB, List.head?_cons, Option.getD_some, List.tail_cons,
    extractPrefix_pairBits, discardPrefix_pairBits, BinaryRational.encode, Signed.encode]

private theorem ratTail_ratWord (q : ℚ) (rest : List Bool) :
    ratTail (ratWord q ++ rest) = rest := by
  rw [ratWord_append_bits]
  simp only [ratTail, List.tail_cons, discardPrefix_pairBits]

private theorem ratWord_ne_nil (q : ℚ) : ratWord q ≠ [] := List.cons_ne_nil _ _

private theorem encode_length_le (q : ℚ) :
    (BinaryRational.encode q).length ≤ (ratWord q).length := by
  have h := ratWord_append_bits q []
  rw [List.append_nil] at h
  rw [h]
  simp only [BinaryRational.encode, Signed.encode, pairBits_length, List.length_cons,
    List.length_nil]
  omega

private theorem flatOf_restricted (T : Table) (F : Finset (Fin T.n)) :
    flatOf (restrictedInput T F) =
      WordList.encode (T.matrix.flatten.map BinaryRational.encode) := by
  rw [flatOf, matrixWordOf_restricted, matrix_flatten]
  exact streamWords_encode ratWord BinaryRational.encode ratHead ratTail ratHead_ratWord
    ratTail_ratWord ratWord_ne_nil encode_length_le _

private theorem denOf_restricted (T : Table) (F : Finset (Fin T.n)) :
    denOf (restrictedInput T F) = T.commonDen.bits := by
  rw [denOf, flatOf_restricted, WordList.mapWith_encode]
  have e : (T.matrix.flatten.map BinaryRational.encode).map
      (fun w => discardPrefix (discardPrefix (pairBits ([], w)))) =
      (T.matrix.flatten.map Rat.den).map Nat.bits := by
    simp only [List.map_map, discardPrefix_pairBits, Function.comp_def, BinaryRational.encode]
  rw [e]
  exact NaturalArray.productWords_encode (T.matrix.flatten.map Rat.den)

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

theorem ctxOf_restricted (T : Table) (sq : T.Square) (F : Finset (Fin T.n)) :
    CtxOK (ctxOf (restrictedInput T F)) T.n T.distance T.k (T.commonDen^2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ctxQ, ctxOf, extractPrefix_pairBits, denOf_restricted, value_bits, pow_two]
  · rw [ctxK, ctxOf, discardPrefix_pairBits, extractPrefix_pairBits, metricOf_restricted,
      Table.encode_bits, discardPrefix_pairBits, extractPrefix_pairBits, value_bits]
  · intro j i
    have hj : j.val < T.matrix.length := by rw [sq.1]; exact j.isLt
    obtain ⟨r, hr⟩ : ∃ r, T.matrix[j.val]? = some r := ⟨_, List.getElem?_eq_getElem hj⟩
    have hi : i.val < r.length := by rw [sq.2 r (List.mem_of_getElem? hr)]; exact i.isLt
    have hflat := flatten_getElem? T.matrix T.n sq.2 j.val i.val hj i.isLt
    rw [hr, Option.getD_some, List.getElem?_eq_getElem hi] at hflat
    rw [distW, ctxN, ctxFlat, ctxOf, discardPrefix_pairBits, discardPrefix_pairBits,
      discardPrefix_pairBits, extractPrefix_pairBits, extractPrefix_pairBits,
      discardPrefix_pairBits, metricOf_restricted, Table.encode_bits, extractPrefix_pairBits,
      value_bits, value_bits, value_bits, flatOf_restricted, WordList.Lookup.run_encode,
      List.getElem?_map, hflat, Option.map_some, Option.getD_some, Table.distance, hr,
      Option.getD_some, List.getElem?_eq_getElem hi, Option.getD_some]

end KMeansLP.FieldMachines
