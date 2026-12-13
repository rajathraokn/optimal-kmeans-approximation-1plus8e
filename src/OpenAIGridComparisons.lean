import OpenAIGridManyRun
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansBundleClosing KMeansStageA KMeansChordObjective

variable {α : Type} [LinearOrder α]

/-- Every tie goes left. Translation by a state-independent constant leaves
    the exact trajectory unchanged, even if the offset has either sign. -/
def sameComparisons (P R : Quadratic α) :=
  ∀ x y, P.eval x ≤ P.eval y ↔ R.eval x ≤ R.eval y

variable {P R : Quadratic α}
omit [LinearOrder α] in
theorem sameComparisons.better_eq (h : sameComparisons P R) (x v : Point α) (l r : ℚ) :
    better P x v l r = better R x v l r := by
  unfold better
  exact if_congr (h _ _) rfl rfl

theorem sameComparisons.run_eq (h : sameComparisons P R) (S : Finset α) (u : Point α)
    (n : ℕ) (x : Point α) :
    KMeansLinkedGrid.run P S u n x = KMeansLinkedGrid.run R S u n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [KMeansLinkedGrid.run,KMeansLinkedGrid.run]
    split
    · rfl
    · rw [ih,pairMove,pairMove,h.better_eq]

theorem sameComparisons.close_eq (h : sameComparisons P R) (S : Finset α) (u x : Point α) :
    closeBlock P S u x = closeBlock R S u x := by
  unfold closeBlock openBlock
  rw [h.run_eq]
  unfold finish
  split
  · exact h.better_eq _ _ _ _
  · rfl

theorem sameComparisons.all_eq (h : sameComparisons P R) (blocks : List (Finset α)) (u x : Point α) :
    closeAll P u blocks x = closeAll R u blocks x := by
  induction blocks generalizing x with
  | nil => rfl
  | cons S l ih => rw [closeAll,closeAll,h.close_eq,ih]

theorem sameComparisons.counts_eq (h : sameComparisons P R) (blocks : List (Finset α)) (q : Point α) :
    roundedCounts P blocks q = roundedCounts R blocks q := by
  unfold roundedCounts
  rw [h.all_eq]

omit [LinearOrder α] in
theorem ignore_constant (u : Point α) (b : Quadratic α) (ts : List (Term α)) :
    sameComparisons (aggregate u {b with constant := 0} ts) (aggregate u b ts) := by
  intro x y
  simp only [eval_aggregate]
  simp only [actual,Quadratic.eval]
  constructor <;> intro H <;> linarith only [H]

#print axioms ignore_constant
#print axioms sameComparisons.counts_eq
end
end KMeansLP.GridEncoding
