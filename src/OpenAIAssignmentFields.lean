import OpenAIMetricAssignment
namespace KMeansLP.MetricSolver
open KMeansHistory KMeansBoxQuery QueryBridge
open scoped BigOperators
set_option maxHeartbeats 800000
noncomputable section

private def RowsOK (q : Question) (x : Fin q.cols → ℚ) : Prop :=
  ∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ)

private abbrev Reader (q : Question) (S : Type) := (x : Fin q.cols → ℚ) → RowsOK q x → S

private theorem read_cast {q r : Question} (he : q = r) {S : Type}
    (f : Reader r S) (x : Fin q.cols → ℚ) (ok : RowsOK q x) :
    (Eq.mpr (congrArg (fun z => Reader z S) he) f) x ok =
       f (fun j => x (j.cast (congrArg Question.cols he.symm))) (by subst r; exact ok) := by
  subst r
  rfl

private theorem and_value {a b : Prop} {T : Sort u} (h : a ∧ b) (f : a → b → T) :
    And.rec f h = f h.1 h.2 := by cases h; rfl

theorem assignment_fields (I : MetricInput) (F : Finset (Fin I.n)) (hf : F.Nonempty) :
    let a := assignment I F hf
    let x := vector I F
    (∀ i, a.opening i = ClaudeAssignmentQuery.primalOf I F x (.inr i)) ∧
    (∀ j i, a.assign j i = ClaudeAssignmentQuery.primalOf I F x (.inl (j,i))) ∧
    (∀ j, a.α j = ClaudeAssignmentQuery.dualOf I F x (service j)) ∧
    (∀ i, a.μ i = ClaudeAssignmentQuery.dualOf I F x (upper i)) ∧
    a.rent = ClaudeAssignmentQuery.dualOf I F x budget := by
  let r := ClaudeAssignmentQuery.assignmentBox I F
  let q := metricQuery I F
  have he : q = r := by
    unfold q r metricQuery
    rw [encode_tableOf,question_tableOf]
  have ok : RowsOK q (vector I F) := (solveWord_spec I F hf).2.1
  have obs : assignment I F hf =
      (Eq.mpr (congrArg (fun z => Reader z (Assignment (ClaudeAssignmentQuery.restrictedDistance I F) I.k)) he)
        (ClaudeAssignmentQuery.assignmentOfBoxVector I F)) (vector I F) ok := rfl
  dsimp only
  rw [obs.trans (read_cast (S := Assignment (ClaudeAssignmentQuery.restrictedDistance I F) I.k) he
    (ClaudeAssignmentQuery.assignmentOfBoxVector I F) (vector I F) ok)]
  simp only [ClaudeAssignmentQuery.assignmentOfBoxVector,and_value]
  exact ⟨fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,rfl⟩

#print axioms assignment_fields
end
end KMeansLP.MetricSolver
