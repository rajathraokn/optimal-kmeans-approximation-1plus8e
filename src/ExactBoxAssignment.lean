import OpenAISupportQuery
import ClaudeParallelAssignmentQuery

namespace KMeansLP.ClaudeAssignmentQuery
open KMeansHistory KMeansBoxQuery
open scoped BigOperators

/-- All columns of the restricted primal-dual slack system in a single bounded query. -/
def assignmentBox (I : MetricInput) (F : Finset (Fin I.n)) : Question :=
  scaledSupportQuestion (rowList I.clients F) (queryMatrix I F) (supportRhs I F)
    (I.commonDen^2) (2^(4*I.encode.length+1)) Finset.univ

theorem assignmentBox_feasible (I : MetricInput) (F : Finset (Fin I.n)) (f : F) :
    (assignmentBox I F).HasWitness := by
  obtain ⟨qp,kp,_,ab,bb,_,_⟩ := query_inputs I F
  exact (scaledSupportQuestion_correct _ _ _ Finset.univ qp kp ab bb).mpr (support_univ I F f)

/-- Convert the very solution returned on the full support into the project's assignment. -/
def assignmentOfBoxVector (I : MetricInput) (F : Finset (Fin I.n)) (x : Fin (assignmentBox I F).cols → ℚ)
    (rows : let q := assignmentBox I F
            ∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ)) :
    Assignment (restrictedDistance I F) I.k := by
  obtain ⟨qp,_,_,ab,bb,_,_⟩ := query_inputs I F
  have h := scaledSupportQuestion_solution _ _ _ Finset.univ qp ab bb x rows
  exact recoveredAssignment I F x h.1 h.2

#print axioms assignmentBox_feasible
#print axioms assignmentOfBoxVector
end KMeansLP.ClaudeAssignmentQuery
