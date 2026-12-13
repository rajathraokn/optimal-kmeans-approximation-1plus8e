import OpenAIQueryWriter
import OpenAIExactWitness
import ClaudeQueryRows

/-!
# From the encoded metric and a facility restriction to the exact boxed query word

OpenAI's pinned Lean 4.34.1 only, because it uses the upstream machine library.

* `restrictedInput T F` is the input word: the encoded metric `T.encode` paired, by OpenAI's
  `pairBits`, with the membership mask of the facility restriction `F`.
* `readQuery` decodes such a word and returns the header of the boxed full-support assignment
  query and its integer rows, built by the coefficient-row constructor `Table.rows`. The
  coefficient-cap exponent is the length of the metric word.
* `colsField`, `rowsField`, `boundField` and `rowWordsField` are the four fields consumed by
  `assembleBoxWord`, as functions of the input word. `queryWord` assembles them.
* `queryWord_restrictedInput`: on every square table and restriction, `queryWord` returns exactly
  `encoding (T.question F T.encode.length)`, the word read by OpenAI's bounded LP machines.
* `fields_restrictedInput` gives the three header fields on a restricted input in closed form,
  and the row field as `rowsWord (T.rows F)`.
* `restricted_query_machine_of_fields` takes any four `PolyComputes` field machines that agree
  with these fields on the restricted input, assembles them with the upstream pair constructor
  and composes the result with OpenAI's exact solver. On a feasible query the composed TM2
  machine outputs the encoded vector that satisfies every query row within the box, in time
  polynomial in the input length, with polynomial output length. `restricted_query_machine` is
  the special case of the four field functions of this file (`queryWord_computes`).
  `restricted_query_machine_of_fields_metric` evaluates both bounds at `3N+1`, where `N` is the
  length of the metric word (`restrictedInput_length_le`).
* `frame_append`, `Table.encode_pairBits` and `ratWord_append` write the metric word in OpenAI's
  `pairBits` format, so the upstream parsers `extractPrefix` and `discardPrefix` read its fields.
  `encodeNat_eq_bits` identifies Mathlib's `encodeNat` with `Nat.bits`, the format of OpenAI's
  binary arithmetic. `Table.encode_bits` and `ratWord_append_bits` restate both forms with it.

`ClaudeFieldAssembly` supplies the four field machines (`queryMachine_solves`), so the premises
left are squareness of the table and feasibility of the query. On Lean 4.20.1, `ClaudeQueryBridge` proves `(tableOf I).encode = I.encode` and
`(tableOf I).question F I.encode.length = ClaudeAssignmentQuery.assignmentBox I F`. So for a
metric input `I` and a nonempty restriction `F`: squareness is `tableOf_square`, feasibility is
`tableOf_feasible` (from `assignmentBox_feasible`), the input word is `pairBits (I.encode, mask F)`,
and a vector satisfying the query rows converts into the restricted assignment by
`assignmentOfTableVector` (from `assignmentOfBoxVector`). Those 4.20.1 theorems are about the
same-source definitions; this 4.34.1 file cannot import them.
-/

namespace KMeansLP.QueryInput
open KMeansBoxQuery
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open scoped BigOperators

/-! ## Row words -/

/-- OpenAI's word for an integer entry: the binary rational encoding of the integer. -/
def intWord (z : ℤ) : List Bool := BinaryRational.encode (z : ℚ)

/-- OpenAI's word for one integer row, as `BinaryRow.encode` of the rational row. -/
def rowWord (p : List ℤ × ℤ) : List Bool :=
  pairBits (WordList.encode (p.1.map intWord), intWord p.2)

/-- OpenAI's word for a list of integer rows, as `BinaryRow.rowsEncode`. -/
def rowsWord (rows : List (List ℤ × ℤ)) : List Bool := WordList.encode (rows.map rowWord)

theorem rowWord_integerRow {m : ℕ} (a : Fin m → ℤ) (b : ℤ) :
    BinaryRow.encode (Ellipsoid.integerRow a b) = rowWord (List.ofFn a, b) := by
  simp only [BinaryRow.encode, Ellipsoid.integerRow, RationalMatrix.rowEncode_eq, rowWord,
    List.map_ofFn]
  rfl

theorem rowsEncode_questionRows (q : Question) :
    BinaryRow.rowsEncode (List.ofFn fun r => Ellipsoid.integerRow (q.coeff r) (q.rhs r)) =
      rowsWord (questionRows q) := by
  simp only [BinaryRow.rowsEncode, rowsWord, questionRows, List.map_ofFn, Function.comp_def,
    rowWord_integerRow]

/-- The boxed query word assembled from its header and its integer rows. -/
def boxWord (cols rows bound : ℕ) (rs : List (List ℤ × ℤ)) : List Bool :=
  assembleBoxWord (List.replicate cols true) (List.replicate rows true) bound.bits (rowsWord rs)

theorem boxWord_encoding (q : Question) :
    boxWord q.cols q.rows q.bound (questionRows q) = encoding q := by
  rw [boxWord, ← rowsEncode_questionRows, assembleBoxWord_eq]

/-! ## The map from the input word to the query fields -/

/-- The input of the restricted query: the encoded metric paired with the facility mask. -/
def restrictedInput (T : Table) (F : Finset (Fin T.n)) : List Bool :=
  pairBits (T.encode, mask F)

/-- Header (columns, rows, box bound) and integer rows of the boxed full-support assignment
query, read from an input word. The coefficient-cap exponent is the length of the metric word.
A malformed metric word gives `none`. -/
def readQuery (w : List Bool) : Option ((ℕ × ℕ × ℕ) × List (List ℤ × ℤ)) :=
  (decodeTable (extractPrefix w)).map fun T =>
    let F := readMask T.n (discardPrefix w)
    let q := T.question F (extractPrefix w).length
    ((q.cols, q.rows, q.bound), T.rows F)

/-- Column count in unary. -/
def colsField (w : List Bool) : List Bool :=
  match readQuery w with
  | some ((c, _, _), _) => List.replicate c true
  | none => []

/-- Row count in unary. -/
def rowsField (w : List Bool) : List Bool :=
  match readQuery w with
  | some ((_, r, _), _) => List.replicate r true
  | none => []

/-- Box bound in binary. -/
def boundField (w : List Bool) : List Bool :=
  match readQuery w with
  | some ((_, _, b), _) => b.bits
  | none => []

/-- The encoded integer rows. -/
def rowWordsField (w : List Bool) : List Bool :=
  match readQuery w with
  | some (_, rs) => rowsWord rs
  | none => []

/-- The boxed query word computed from the input word. -/
def queryWord (w : List Bool) : List Bool :=
  assembleBoxWord (colsField w) (rowsField w) (boundField w) (rowWordsField w)

theorem readQuery_restrictedInput (T : Table) (sq : T.Square) (F : Finset (Fin T.n)) :
    readQuery (restrictedInput T F) =
      some (((T.question F T.encode.length).cols, (T.question F T.encode.length).rows,
        (T.question F T.encode.length).bound), T.rows F) := by
  unfold readQuery restrictedInput
  rw [extractPrefix_pairBits, discardPrefix_pairBits, decodeTable_encode T sq]
  simp only [Option.map_some, readMask_mask]

theorem restrictedInput_length (T : Table) (F : Finset (Fin T.n)) :
    (restrictedInput T F).length = 2*T.encode.length + 1 + T.n := by
  simp only [restrictedInput, pairBits_length, mask_length]

theorem restrictedInput_length_le (T : Table) (F : Finset (Fin T.n)) :
    (restrictedInput T F).length ≤ 3*T.encode.length + 1 := by
  have := T.n_le_encode
  rw [restrictedInput_length]
  omega

/-! ## The metric word in OpenAI's pair format -/

/-- A framed block followed by any suffix is OpenAI's pair of the block and the suffix. -/
theorem frame_append (v rest : List Bool) : frame v ++ rest = pairBits (v, rest) := by
  induction v with
  | nil => rfl
  | cons b bs ih => simp [frame, pairBits, ih]

/-- The metric word: `n`, then `k`, then the two masks and the distance rows. -/
theorem Table.encode_pairBits (T : Table) :
    T.encode = pairBits (Computability.encodeNat T.n, pairBits (Computability.encodeNat T.k,
      mask T.clients ++ mask T.facilities ++ (T.matrix.map rowEncoding).flatten)) := by
  simp only [Table.encode, List.append_assoc]
  rw [frame_append, frame_append]

/-- One distance followed by any suffix: the sign bit, then the numerator magnitude and the
denominator, each paired. -/
theorem ratWord_append (q : ℚ) (rest : List Bool) :
    ratWord q ++ rest = decide (q.num < 0) :: pairBits (Computability.encodeNat q.num.natAbs,
      pairBits (Computability.encodeNat q.den, rest)) := by
  simp only [ratWord, List.cons_append, List.append_assoc]
  rw [frame_append, frame_append]

/-- Mathlib's binary word of a natural number is its list of bits, least significant first, the
format of OpenAI's binary arithmetic. -/
theorem encodeNat_eq_bits (n : ℕ) : Computability.encodeNat n = n.bits := by
  rw [Computability.encodeNat, ← Num.ofNat'_eq]
  induction n using Nat.binaryRec' with
  | zero => rw [Num.ofNat', Nat.binaryRec_zero, Nat.zero_bits]; rfl
  | bit b n h ih =>
    rw [Num.ofNat'_bit, Nat.bits_append_bit n b h, ← ih]
    cases b with
    | true => cases Num.ofNat' n <;> rfl
    | false =>
      have hn : n ≠ 0 := fun e => Bool.false_ne_true (h e)
      have hx : Num.ofNat' n ≠ 0 := by
        intro e
        apply hn
        have := congrArg (fun x : Num => (x : ℕ)) e
        simpa [Num.ofNat'_eq, Num.to_of_nat] using this
      revert hx
      cases Num.ofNat' n with
      | zero => intro hx; exact absurd rfl hx
      | pos p => intro _; rfl

/-- The metric word with OpenAI's binary naturals. -/
theorem Table.encode_bits (T : Table) :
    T.encode = pairBits (T.n.bits, pairBits (T.k.bits,
      mask T.clients ++ mask T.facilities ++ (T.matrix.map rowEncoding).flatten)) := by
  rw [Table.encode_pairBits]
  simp only [encodeNat_eq_bits]

/-- One distance followed by any suffix, with OpenAI's binary naturals. -/
theorem ratWord_append_bits (q : ℚ) (rest : List Bool) :
    ratWord q ++ rest = decide (q.num < 0) :: pairBits (q.num.natAbs.bits,
      pairBits (q.den.bits, rest)) := by
  rw [ratWord_append]
  simp only [encodeNat_eq_bits]

/-- The query word of a restricted input is exactly the word of the boxed full-support query. -/
theorem queryWord_restrictedInput (T : Table) (sq : T.Square) (F : Finset (Fin T.n)) :
    queryWord (restrictedInput T F) = encoding (T.question F T.encode.length) := by
  rw [← boxWord_encoding, Table.rows_eq]
  simp only [queryWord, colsField, rowsField, boundField, rowWordsField,
    readQuery_restrictedInput T sq F, boxWord]

/-- What the four field machines must output on a restricted input. Here `c = |T.clients|` counts
all clients of the table, `f = |F|` the facilities of the restriction, and `N` is the length of the
metric word `T.encode`: `9cf+3c+9f+4` columns and `21cf+7c+21f+10` rows in unary, the box bound
`certificateBound rows (2^(4N+1))` in binary, and the encoded rows of `Table.rows`. -/
theorem fields_restrictedInput (T : Table) (sq : T.Square) (F : Finset (Fin T.n)) :
    colsField (restrictedInput T F) =
        List.replicate (9*(T.clients.card*F.card) + 3*T.clients.card + 9*F.card + 4) true ∧
      rowsField (restrictedInput T F) =
        List.replicate (21*(T.clients.card*F.card) + 7*T.clients.card + 21*F.card + 10) true ∧
      boundField (restrictedInput T F) = (certificateBound
        (21*(T.clients.card*F.card) + 7*T.clients.card + 21*F.card + 10)
        (2^(4*T.encode.length+1))).bits ∧
      rowWordsField (restrictedInput T F) = rowsWord (T.rows F) := by
  simp only [colsField, rowsField, boundField, rowWordsField, readQuery_restrictedInput T sq F,
    Table.question_cols, Table.question_rows, Table.question_bound]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-! ## Machines -/

/-- Machines for the four fields give a polynomial-time machine for the query word. -/
noncomputable def queryWord_computes (hc : PolyComputes colsField) (hr : PolyComputes rowsField)
    (hb : PolyComputes boundField) (hw : PolyComputes rowWordsField) : PolyComputes queryWord :=
  assembleBoxWord_computes hc hr hb hw

/-- Any four polynomial-time field machines that agree with the specified fields on the
restricted input (see `fields_restrictedInput`) build the exact query word. Composed with OpenAI's
exact solver, the TM2 machine outputs on a feasible query the encoded vector that satisfies every
query row within the box. Time and output length are polynomial in the input length. The field
machines are unconstrained on other words. -/
theorem restricted_query_machine_of_fields {c r b s : List Bool → List Bool}
    (hc : PolyComputes c) (hr : PolyComputes r) (hb : PolyComputes b) (hs : PolyComputes s)
    (T : Table) (sq : T.Square) (F : Finset (Fin T.n))
    (ec : c (restrictedInput T F) = colsField (restrictedInput T F))
    (er : r (restrictedInput T F) = rowsField (restrictedInput T F))
    (eb : b (restrictedInput T F) = boundField (restrictedInput T F))
    (es : s (restrictedInput T F) = rowWordsField (restrictedInput T F))
    (feasible : (T.question F T.encode.length).HasWitness) :
    let M := (assembleBoxWord_computes hc hr hb hs).comp BinaryExactSolve.run_computes
    let q := T.question F T.encode.length
    let w := restrictedInput T F
    ∃ x : Fin q.cols → ℚ,
      Nonempty (Turing.TM2OutputsInTime M.program.machine w
        (some (true :: RationalMatrix.rowEncode x)) (M.time.eval w.length)) ∧
      (true :: RationalMatrix.rowEncode x).length ≤ M.lengthPolynomial.eval w.length ∧
      (∀ i, (∑ j, (q.coeff i j : ℚ) * x j) ≤ (q.rhs i : ℚ)) ∧ ∀ j, |x j| ≤ (q.bound : ℚ) := by
  intro M q w
  obtain ⟨x, run, rows, box⟩ := exact_witness q feasible
  have word : assembleBoxWord (c w) (r w) (b w) (s w) = encoding q := by
    rw [ec, er, eb, es]
    exact queryWord_restrictedInput T sq F
  have out : (BinaryExactSolve.run ∘ fun y => assembleBoxWord (c y) (r y) (b y) (s y)) w =
      true :: RationalMatrix.rowEncode x := by
    change BinaryExactSolve.run (assembleBoxWord (c w) (r w) (b w) (s w)) = _
    rw [word]
    exact run
  have h := M.outputs w
  have l := M.length_bound w
  rw [out] at h l
  exact ⟨x, ⟨h⟩, l, rows, box⟩

/-- The same composed machine for the four field functions of this file. -/
theorem restricted_query_machine (hc : PolyComputes colsField) (hr : PolyComputes rowsField)
    (hb : PolyComputes boundField) (hw : PolyComputes rowWordsField)
    (T : Table) (sq : T.Square) (F : Finset (Fin T.n))
    (feasible : (T.question F T.encode.length).HasWitness) :
    let M := (queryWord_computes hc hr hb hw).comp BinaryExactSolve.run_computes
    let q := T.question F T.encode.length
    let w := restrictedInput T F
    ∃ x : Fin q.cols → ℚ,
      Nonempty (Turing.TM2OutputsInTime M.program.machine w
        (some (true :: RationalMatrix.rowEncode x)) (M.time.eval w.length)) ∧
      (true :: RationalMatrix.rowEncode x).length ≤ M.lengthPolynomial.eval w.length ∧
      (∀ i, (∑ j, (q.coeff i j : ℚ) * x j) ≤ (q.rhs i : ℚ)) ∧ ∀ j, |x j| ≤ (q.bound : ℚ) :=
  restricted_query_machine_of_fields hc hr hb hw T sq F rfl rfl rfl rfl feasible

/-- `restricted_query_machine_of_fields` with its time and output-length bounds evaluated at
`3N+1`, where `N` is the length of the metric word `T.encode`. -/
theorem restricted_query_machine_of_fields_metric {c r b s : List Bool → List Bool}
    (hc : PolyComputes c) (hr : PolyComputes r) (hb : PolyComputes b) (hs : PolyComputes s)
    (T : Table) (sq : T.Square) (F : Finset (Fin T.n))
    (ec : c (restrictedInput T F) = colsField (restrictedInput T F))
    (er : r (restrictedInput T F) = rowsField (restrictedInput T F))
    (eb : b (restrictedInput T F) = boundField (restrictedInput T F))
    (es : s (restrictedInput T F) = rowWordsField (restrictedInput T F))
    (feasible : (T.question F T.encode.length).HasWitness) :
    let M := (assembleBoxWord_computes hc hr hb hs).comp BinaryExactSolve.run_computes
    let q := T.question F T.encode.length
    ∃ x : Fin q.cols → ℚ,
      Nonempty (Turing.TM2OutputsInTime M.program.machine (restrictedInput T F)
        (some (true :: RationalMatrix.rowEncode x)) (M.time.eval (3*T.encode.length+1))) ∧
      (true :: RationalMatrix.rowEncode x).length ≤
        M.lengthPolynomial.eval (3*T.encode.length+1) ∧
      (∀ i, (∑ j, (q.coeff i j : ℚ) * x j) ≤ (q.rhs i : ℚ)) ∧ ∀ j, |x j| ≤ (q.bound : ℚ) := by
  intro M q
  obtain ⟨x, ⟨h⟩, l, rows, box⟩ :=
    restricted_query_machine_of_fields hc hr hb hs T sq F ec er eb es feasible
  have size := restrictedInput_length_le T F
  exact ⟨x, ⟨⟨h.toEvalsTo, h.steps_le_m.trans (polynomial_monotone _ size)⟩⟩,
    l.trans (polynomial_monotone _ size), rows, box⟩

#print axioms queryWord_restrictedInput
#print axioms fields_restrictedInput
#print axioms restricted_query_machine_of_fields
#print axioms restricted_query_machine
#print axioms restricted_query_machine_of_fields_metric
#print axioms encodeNat_eq_bits
#print axioms Table.encode_bits
#print axioms ratWord_append_bits
end KMeansLP.QueryInput

open Lean Elab Command in
run_cmd do
  for decl in [`KMeansLP.QueryInput.queryWord_restrictedInput,
      `KMeansLP.QueryInput.fields_restrictedInput,
      `KMeansLP.QueryInput.restricted_query_machine_of_fields,
      `KMeansLP.QueryInput.restricted_query_machine,
      `KMeansLP.QueryInput.restricted_query_machine_of_fields_metric,
      `KMeansLP.QueryInput.Table.encode_pairBits,
      `KMeansLP.QueryInput.ratWord_append,
      `KMeansLP.QueryInput.encodeNat_eq_bits,
      `KMeansLP.QueryInput.Table.encode_bits,
      `KMeansLP.QueryInput.ratWord_append_bits,
      `KMeansLP.QueryInput.Table.question_bound,
      `KMeansLP.QueryInput.questionRows_assignmentQuestion,
      `KMeansLP.QueryInput.decodeTable_encode] do
    unless (← getEnv).contains decl do
      throwError "Unknown declaration {decl} in the axiom check"
    for ax in (← collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
