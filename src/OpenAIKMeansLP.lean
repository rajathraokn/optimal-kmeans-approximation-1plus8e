import OpenAIBoxLength
import OpenAISupportQuery

namespace KMeansLP
open KMeansPivot KMeansBoxQuery

/-- The bit returned to the k-means search characterizes feasibility on both branches. -/
theorem openAI_answers_support {R : Type*} {n : ℕ} (ids : List R) (A : R → Fin n → ℚ) (b : R → ℚ)
    (S : Finset (Fin n)) {Q K : ℕ} (qp : 0 < Q) (kp : 1 ≤ K)
    (ab : ∀ i ∈ ids, ∀ j, Scaled Q K (A i j)) (bb : ∀ i ∈ ids, Scaled Q K (b i)) :
    answer (scaledSupportQuestion ids A b Q K S) = true ↔ SupportFeasible ids A b S :=
  (answer_correct _).trans (scaledSupportQuestion_correct ids A b S qp kp ab bb)

/-- The actual k-means basis search, run with OpenAI's Boolean decision procedure. -/
theorem solveWithOpenAI {R : Type*} {n : ℕ} (ids : List R) (A : R → Fin n → ℚ) (b : R → ℚ)
    {Q K : ℕ} (qp : 0 < Q) (kp : 1 ≤ K)
    (ab : ∀ i ∈ ids, ∀ j, Scaled Q K (A i j)) (bb : ∀ i ∈ ids, Scaled Q K (b i))
    (S : Finset (Fin n)) (feasible : SupportFeasible ids A b S) :
    ∃ x, solveWithQueries ids A b (fun T => answer (scaledSupportQuestion ids A b Q K T)) S = some x ∧
      (∀ j, 0 ≤ x j) ∧ (∀ j ∉ S, x j = 0) ∧ ∀ i ∈ ids, moment S (A i) x = b i :=
  solveWithBoxQueries ids A b answer answer_correct qp kp ab bb S feasible

/-- The exact string fed to the decision machine for each support has polynomial length. -/
theorem openAIQueryBits {R : Type*} {n : ℕ} (ids : List R) (A : R → Fin n → ℚ) (b : R → ℚ)
    {Q K L : ℕ} (kp : 1 ≤ K) (cap : K ≤ 2^L)
    (ab : ∀ i ∈ ids, ∀ j, Scaled Q K (A i j)) (bb : ∀ i ∈ ids, Scaled Q K (b i))
    (S : Finset (Fin n)) :
    let m := 2*ids.length+n
    let D := m*(2*m+2*L+1)
    let field := 3*L+6
    let row := 2*(n*(2*field+2))+1+field
    (encoding (scaledSupportQuestion ids A b Q K S)).length ≤
      2*n+1 + (2*m+1 + (2*(D+1)+1 + m*(2*row+2))) := by
  let m := 2*ids.length+n
  let a := fun i j => scaledEntry Q (A i j)
  let rhs := fun i => scaledEntry Q (b i)
  let q := scaledSupportQuestion ids A b Q K S
  have entries := scaledSupportQuestion_entries ids A b S kp ab bb
  have h := encoding_length q L (m*(2*m+2*L+1))
    (fun i j => ((entries i).1 j).trans cap) (fun i => (entries i).2.trans cap)
    (supportBoxQuestion_bound ids a rhs K L S cap)
  have size : q.rows = m := supportBoxQuestion_rows ids a rhs K S
  have cols : q.cols = n := rfl
  simpa only [size,cols] using h

#print axioms openAI_answers_support
#print axioms solveWithOpenAI
#print axioms openAIQueryBits
end KMeansLP

open Lean Elab Command in
run_cmd do
  for name in [`KMeansBoxQuery.computation, `KMeansBoxQuery.finite_work_alphabet,
      `KMeansBoxQuery.answer_correct, `KMeansLP.openAI_answers_support,
      `KMeansLP.solveWithOpenAI, `KMeansLP.openAIQueryBits] do
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
