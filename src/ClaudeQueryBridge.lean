import ExactBoxAssignment
import ClaudeQueryRows

/-!
# The table query of a metric input is the project's boxed assignment query

Project Lean 4.20.1. `ClaudeQueryInput` and `ClaudeQueryRows` are compiled from the same source
on this toolchain and on OpenAI's pinned Lean 4.34.1.

* `tableOf I` is the table of a metric input. It is square (`tableOf_square`), its word is the
  metric word (`encode_tableOf`), and its distances and common denominator are those of `I`.
* `question_tableOf`: for every facility restriction `F`, the table query with cap exponent
  `I.encode.length` is `ClaudeAssignmentQuery.assignmentBox I F`.
* Hence, for `T = tableOf I` and every nonempty restriction `F`, the squareness and feasibility
  premises (`sq`, `feasible`) of `restricted_query_machine_of_fields` on Lean 4.34.1 hold
  (`tableOf_square`, `tableOf_feasible`). They are proved here for the same-source definitions;
  the 4.34.1 file cannot import them. The four `PolyComputes` field machines are supplied on
  4.34.1 by `ClaudeFieldAssembly` (`queryMachine_solves`). A vector satisfying the rows of the
  table query, such as the one that machine outputs, converts into the project's restricted
  assignment (`assignmentOfTableVector`); decoding the machine's output word is not formalized. `Table.rows` lists the rows of `assignmentBox I F`
  (`rows_assignmentBox`).
-/

namespace KMeansLP.QueryBridge
open KMeansHistory KMeansBoxQuery
open scoped BigOperators

/-- The table of a metric input: its fields and its row-major distance matrix. -/
def tableOf (I : MetricInput) : QueryInput.Table :=
  ⟨I.n, I.k, I.clients, I.facilities, I.matrix⟩

theorem tableOf_square (I : MetricInput) : (tableOf I).Square := by
  refine ⟨by simp [tableOf, MetricInput.matrix], fun r hr => ?_⟩
  simp only [tableOf, MetricInput.matrix, List.mem_ofFn] at hr
  obtain ⟨i, rfl⟩ := hr
  simp [tableOf]

theorem frame_eq : QueryInput.frame = KMeansHistory.frame := by
  funext v
  induction v with
  | nil => rfl
  | cons b bs ih => simp only [QueryInput.frame, KMeansHistory.frame, ih]

theorem ratWord_eq : QueryInput.ratWord = KMeansHistory.ratWord := by
  funext q
  rw [QueryInput.ratWord, KMeansHistory.ratWord, frame_eq]

theorem rowEncoding_eq : QueryInput.rowEncoding = KMeansHistory.rowEncoding := by
  funext xs
  rw [QueryInput.rowEncoding, KMeansHistory.rowEncoding, ratWord_eq]

/-- The table word is the metric word. -/
theorem encode_tableOf (I : MetricInput) : (tableOf I).encode = I.encode := by
  rw [metric_encoding, QueryInput.Table.encode, frame_eq, rowEncoding_eq]
  rfl

theorem decodeTable_metric (I : MetricInput) :
    QueryInput.decodeTable I.encode = some (tableOf I) := by
  rw [← encode_tableOf]
  exact QueryInput.decodeTable_encode _ (tableOf_square I)

theorem distance_tableOf (I : MetricInput) : (tableOf I).distance = I.d := by
  funext i j
  have hi : (i : ℕ) < I.n := i.isLt
  have hj : (j : ℕ) < I.n := j.isLt
  simp [QueryInput.Table.distance, tableOf, MetricInput.matrix, List.getElem?_ofFn, hi, hj]
  rfl

theorem commonDen_tableOf (I : MetricInput) : (tableOf I).commonDen = I.commonDen :=
  rfl

/-! ## The LP data are the project's -/

theorem rowList_eq {n : ℕ} (C F : Finset (Fin n)) :
    QueryInput.rowList C F = ClaudeAssignmentQuery.rowList C F :=
  rfl

theorem colList_eq {n : ℕ} (C F : Finset (Fin n)) :
    QueryInput.colList C F = ClaudeAssignmentQuery.colList C F :=
  rfl

/-- The two copies elaborate different but equal `DecidableEq` instances on the joint rows;
`congr` identifies them by subsingleton elimination. -/
theorem supportMatrix_eq (I : MetricInput) (F : Finset (Fin I.n)) :
    QueryInput.supportMatrix I.d I.clients F I.k = ClaudeAssignmentQuery.supportMatrix I F := by
  funext r c
  cases c <;> simp only [QueryInput.supportMatrix, ClaudeAssignmentQuery.supportMatrix] <;> congr

theorem supportRhs_eq (I : MetricInput) (F : Finset (Fin I.n)) :
    QueryInput.supportRhs I.d I.clients F I.k = ClaudeAssignmentQuery.supportRhs I F :=
  rfl

theorem queryMatrix_eq (I : MetricInput) (F : Finset (Fin I.n)) :
    QueryInput.queryMatrix I.d I.clients F I.k = ClaudeAssignmentQuery.queryMatrix I F := by
  funext r j
  show QueryInput.supportMatrix I.d I.clients F I.k r _ = ClaudeAssignmentQuery.supportMatrix I F r _
  rw [supportMatrix_eq]
  rfl

/-- The table query of a metric input is `assignmentBox`. -/
theorem question_tableOf (I : MetricInput) (F : Finset (Fin I.n)) :
    (tableOf I).question F I.encode.length = ClaudeAssignmentQuery.assignmentBox I F := by
  show QueryInput.assignmentQuestion (tableOf I).distance I.clients F I.k
    ((tableOf I).commonDen^2) (2^(4*I.encode.length+1)) = _
  rw [distance_tableOf]
  show scaledSupportQuestion (QueryInput.rowList I.clients F)
    (QueryInput.queryMatrix I.d I.clients F I.k) (QueryInput.supportRhs I.d I.clients F I.k)
    (I.commonDen^2) (2^(4*I.encode.length+1)) Finset.univ = _
  rw [queryMatrix_eq]
  rfl

/-- The coefficient-row constructor lists the rows of `assignmentBox`. -/
theorem rows_assignmentBox (I : MetricInput) (F : Finset (Fin I.n)) :
    QueryInput.questionRows (ClaudeAssignmentQuery.assignmentBox I F) = (tableOf I).rows F := by
  rw [← question_tableOf]
  exact QueryInput.Table.rows_eq _ _ _

/-- The feasibility premise of `restricted_query_machine` for a nonempty restriction. -/
theorem tableOf_feasible (I : MetricInput) (F : Finset (Fin I.n)) (f : F) :
    ((tableOf I).question F (tableOf I).encode.length).HasWitness := by
  rw [encode_tableOf, question_tableOf]
  exact ClaudeAssignmentQuery.assignmentBox_feasible I F f

/-- A vector satisfying every row of the table query gives the project's restricted assignment. -/
def assignmentOfTableVector (I : MetricInput) (F : Finset (Fin I.n))
    (x : Fin ((tableOf I).question F (tableOf I).encode.length).cols → ℚ)
    (rows : ∀ i, (∑ j, (((tableOf I).question F (tableOf I).encode.length).coeff i j : ℚ) * x j) ≤
      (((tableOf I).question F (tableOf I).encode.length).rhs i : ℚ)) :
    Assignment (ClaudeAssignmentQuery.restrictedDistance I F) I.k := by
  have e : (tableOf I).question F (tableOf I).encode.length =
      ClaudeAssignmentQuery.assignmentBox I F := by
    rw [encode_tableOf, question_tableOf]
  revert x rows
  rw [e]
  exact ClaudeAssignmentQuery.assignmentOfBoxVector I F

#print axioms encode_tableOf
#print axioms decodeTable_metric
#print axioms question_tableOf
#print axioms rows_assignmentBox
#print axioms tableOf_feasible
#print axioms assignmentOfTableVector
end KMeansLP.QueryBridge
