import ClaudeQueryInput

/-!
# The coefficient-row constructor lists the rows of the boxed assignment query

Toolchain-neutral source, checked with the project's Lean 4.20.1 and OpenAI's pinned Lean 4.34.1.

* `questionRows q` lists the integer rows of a boxed query `q` in row order. Each row is its
  coefficient list and its right-hand side.
* `questionRows_assignmentQuestion` proves that `queryRows` computes exactly these rows for the
  boxed full-support assignment query. `Table.rows_eq` states this for `Table.question`, for
  every coefficient-cap exponent.
* `assignmentQuestion_cols`, `assignmentQuestion_rows` and `assignmentQuestion_bound` give the
  three header fields. `rowList_length` and `colList_length` give the counts in closed form in
  the numbers of clients and facilities. `queryRows_length` and `queryRows_width` give the shape
  of the constructed rows.
-/

namespace KMeansLP.QueryInput
open KMeansBoxQuery

open private supportRows masked from OpenAISupportQuery

/-- The integer rows of a boxed query in row order: coefficient list and right-hand side. -/
def questionRows (q : Question) : List (List ℤ × ℤ) :=
  List.ofFn fun r => (List.ofFn (q.coeff r), q.rhs r)

theorem ofFn_get_map {α β : Type*} (l : List α) (f : α → β) :
    List.ofFn (fun i => f (l.get i)) = l.map f := by
  apply List.ext_getElem <;> simp

/-- The rows of `supportBoxQuestion` are the rows of the private `supportRows`. -/
theorem questionRows_supportBox {R : Type*} {m : ℕ} (ids : List R) (a : R → Fin m → ℤ)
    (b : R → ℤ) (K : ℕ) (S : Finset (Fin m)) :
    questionRows (supportBoxQuestion ids a b K S) =
      (supportRows ids a b S).map (fun p => (List.ofFn p.1, p.2)) :=
  ofFn_get_map (supportRows ids a b S) (fun p => (List.ofFn p.1, p.2))

/-- On the full support no coefficient is masked. -/
theorem supportRows_univ {R : Type*} {m : ℕ} (ids : List R) (a : R → Fin m → ℤ) (b : R → ℤ) :
    (supportRows ids a b Finset.univ).map (fun p => (List.ofFn p.1, p.2)) =
      ids.map (fun i => (List.ofFn (a i), b i)) ++
      ids.map (fun i => ((List.ofFn (a i)).map (fun z => -z), -b i)) ++
      (List.finRange m).map (fun j =>
        ((List.finRange m).map (fun t => if t = j then (-1 : ℤ) else 0), 0)) := by
  have keep (i : R) : masked Finset.univ (a i) = a i := by
    funext j
    simp [masked]
  simp only [supportRows, List.map_append, List.map_map, List.ofFn_eq_map]
  congr 1
  · congr 1
    · congr 1
      funext i
      simp only [Function.comp_apply, keep]
    · congr 1
      funext i
      simp only [Function.comp_apply, keep]
      rfl

/-- The constructor `queryRows` lists the rows of the boxed full-support assignment query. -/
theorem questionRows_assignmentQuestion {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n))
    (k Q K : ℕ) : questionRows (assignmentQuestion d C F k Q K) = queryRows d C F k Q := by
  have row (r : JointRow C F) :
      List.ofFn (fun j => scaledEntry Q (queryMatrix d C F k r j)) = intRow d C F k Q r :=
    ofFn_get_map (colList C F) (fun c => scaledEntry Q (supportMatrix d C F k r c))
  rw [show assignmentQuestion d C F k Q K =
      supportBoxQuestion (rowList C F) (fun i j => scaledEntry Q (queryMatrix d C F k i j))
        (fun i => scaledEntry Q (supportRhs d C F k i)) K Finset.univ from rfl,
    questionRows_supportBox, supportRows_univ]
  simp only [row]
  rfl

theorem Table.rows_eq (T : Table) (F : Finset (Fin T.n)) (N : ℕ) :
    questionRows (T.question F N) = T.rows F :=
  questionRows_assignmentQuestion _ _ _ _ _ _

/-! ## Header fields -/

theorem assignmentQuestion_cols {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n))
    (k Q K : ℕ) : (assignmentQuestion d C F k Q K).cols = (colList C F).length :=
  rfl

theorem assignmentQuestion_rows {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n))
    (k Q K : ℕ) :
    (assignmentQuestion d C F k Q K).rows = 2*(rowList C F).length + (colList C F).length :=
  supportBoxQuestion_rows _ _ _ _ _

theorem assignmentQuestion_bound {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n))
    (k Q K : ℕ) :
    (assignmentQuestion d C F k Q K).bound =
      certificateBound (2*(rowList C F).length + (colList C F).length) K := by
  show certificateBound (assignmentQuestion d C F k Q K).rows K = _
  rw [assignmentQuestion_rows]

theorem ascending_length {n : ℕ} (S : Finset (Fin n)) : (ascending S).length = S.card := by
  simp [ascending]

theorem columns_length {n : ℕ} (C F : Finset (Fin n)) :
    (columns C F).length = C.card*F.card + F.card := by
  have plen : ((ascending C).product (ascending F)).length = C.card*F.card :=
    (List.length_product (ascending C) (ascending F)).trans
      (by rw [ascending_length, ascending_length])
  simp only [columns, List.length_append, List.length_map, plen, ascending_length]

theorem constraintRows_length {n : ℕ} (C F : Finset (Fin n)) :
    (constraintRows C F).length = 2*(C.card*F.card) + C.card + 2*F.card + 1 := by
  have plen : ((ascending C).product (ascending F)).length = C.card*F.card :=
    (List.length_product (ascending C) (ascending F)).trans
      (by rw [ascending_length, ascending_length])
  simp only [constraintRows, List.length_append, List.length_map, List.length_cons,
    List.length_nil, plen, ascending_length]
  ring

/-- `6|C||F|+2|C|+6|F|+3` joint rows. -/
theorem rowList_length {n : ℕ} (C F : Finset (Fin n)) :
    (rowList C F).length = 6*(C.card*F.card) + 2*C.card + 6*F.card + 3 := by
  simp only [rowList, List.length_append, List.length_map, List.length_cons, List.length_nil,
    columns_length, constraintRows_length]
  ring

/-- `9|C||F|+3|C|+9|F|+4` columns. -/
theorem colList_length {n : ℕ} (C F : Finset (Fin n)) :
    (colList C F).length = 9*(C.card*F.card) + 3*C.card + 9*F.card + 4 := by
  simp only [colList, List.length_append, List.length_map, columns_length,
    constraintRows_length, rowList_length]
  ring

/-- Header fields of the table query in closed form: `9cf+3c+9f+4` columns and `21cf+7c+21f+10`
rows, where `c = |T.clients|` counts all clients of the table and `f = |F|` the facilities of the
restriction, and box bound `certificateBound rows (2^(4N+1))`. -/
theorem Table.question_cols (T : Table) (F : Finset (Fin T.n)) (N : ℕ) :
    (T.question F N).cols = 9*(T.clients.card*F.card) + 3*T.clients.card + 9*F.card + 4 := by
  rw [Table.question, assignmentQuestion_cols, colList_length]

theorem Table.question_rows (T : Table) (F : Finset (Fin T.n)) (N : ℕ) :
    (T.question F N).rows = 21*(T.clients.card*F.card) + 7*T.clients.card + 21*F.card + 10 := by
  rw [Table.question, assignmentQuestion_rows, rowList_length, colList_length]
  ring

theorem Table.question_bound (T : Table) (F : Finset (Fin T.n)) (N : ℕ) :
    (T.question F N).bound = certificateBound
      (21*(T.clients.card*F.card) + 7*T.clients.card + 21*F.card + 10) (2^(4*N+1)) := by
  rw [Table.question, assignmentQuestion_bound, rowList_length, colList_length]
  congr 1
  ring

/-- The two masks make the metric word at least `2n` long. -/
theorem Table.n_le_encode (T : Table) : T.n ≤ T.encode.length := by
  simp only [Table.encode, List.length_append, mask_length]
  omega

/-! ## Shape of the constructed rows -/

theorem queryRows_length {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n)) (k Q : ℕ) :
    (queryRows d C F k Q).length = 2*(rowList C F).length + (colList C F).length := by
  simp only [queryRows, List.length_append, List.length_map, List.length_finRange]
  ring

theorem queryRows_width {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n)) (k Q : ℕ) :
    ∀ p ∈ queryRows d C F k Q, p.1.length = (colList C F).length := by
  intro p hp
  simp only [queryRows, List.mem_append, List.mem_map] at hp
  rcases hp with (⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) | ⟨j, _, rfl⟩
  · simp only [intRow, List.length_map]
  · simp only [intRow, List.length_map]
  · simp only [List.length_map, List.length_finRange]

#print axioms questionRows_assignmentQuestion
#print axioms assignmentQuestion_bound
#print axioms colList_length
#print axioms queryRows_width
end KMeansLP.QueryInput
