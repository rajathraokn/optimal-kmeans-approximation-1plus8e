import ClaudeFieldAssembly
import ClaudeQueryBridge

namespace KMeansLP.MetricSolver
open KMeansHistory KMeansBoxQuery QueryInput QueryBridge FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations
open scoped BigOperators
noncomputable section

/-- The actual output word of the compiled restricted-query program. -/
def solveWord (w : List Bool) : List Bool :=
  BinaryExactSolve.run (assembleBoxWord (colsM w) (rowsM w) (boundM w) (rowWordsM w))

def metricQuery (I : MetricInput) (F : Finset (Fin I.n)) :=
  (tableOf I).question F (tableOf I).encode.length

def vector (I : MetricInput) (F : Finset (Fin I.n)) (j : Fin (metricQuery I F).cols) : ℚ :=
  BinaryRational.decode (WordList.Lookup.run (pairBits (j.val.bits,
    (solveWord (restrictedInput (tableOf I) F)).tail)))

theorem solveWord_spec (I : MetricInput) (F : Finset (Fin I.n)) (hf : F.Nonempty) :
    let q := metricQuery I F
    let x := vector I F
    let w := restrictedInput (tableOf I) F
    solveWord w = true :: RationalMatrix.rowEncode x ∧
      (∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ)) ∧ ∀ j, |x j| ≤ (q.bound : ℚ) := by
  let T := tableOf I
  let w := restrictedInput T F
  have sq := tableOf_square I
  obtain ⟨f,mem⟩ := hf
  obtain ⟨v,out,rows,box⟩ := exact_witness (metricQuery I F) (tableOf_feasible I F ⟨f,mem⟩)
  have he : solveWord w = true :: RationalMatrix.rowEncode v := by
    unfold solveWord
    change BinaryExactSolve.run (assembleBoxWord (colsM (restrictedInput T F)) _ _ _) = _
    rw [colsM_restricted T sq F,rowsM_restricted T sq F,boundM_restricted T sq F,rowWordsM_restricted T sq F]
    change BinaryExactSolve.run (queryWord (restrictedInput T F)) = _
    rw [queryWord_restrictedInput T sq F]
    exact out
  have eq : vector I F = v := by
    funext j
    change BinaryRational.decode (WordList.Lookup.run (pairBits (j.val.bits,(solveWord w).tail))) = _
    rw [he,RationalMatrix.rowEncode_eq]
    exact (congrArg BinaryRational.decode (WordList.lookup_ofFn j _)).trans (BinaryRational.decode_encode _)
  exact ⟨eq ▸ he, eq ▸ rows, eq ▸ box⟩

/-- The squared-distance primal/dual assignment read from the specific solver output. -/
def assignment (I : MetricInput) (F : Finset (Fin I.n)) (hf : F.Nonempty) :
    Assignment (ClaudeAssignmentQuery.restrictedDistance I F) I.k :=
  assignmentOfTableVector I F (vector I F) (solveWord_spec I F hf).2.1

#print axioms assignment
end
end KMeansLP.MetricSolver
