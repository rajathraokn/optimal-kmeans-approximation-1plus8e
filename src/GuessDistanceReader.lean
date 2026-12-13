import ClaudeGuessSource
import ClaudeHardCompose

/-! The distance-stream parser on the native binary-machine toolchain.
Its iteration limit and size bound hold for every word, including incomplete frames. -/

namespace KMeansRuntime.Guess

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic KMeansLP.FieldMachines KMeansRuntime.Format KMeansRuntime.Hard

private theorem prefix_budget (x : List Bool) :
    (firstWord x).length + (restWord x).length ≤ x.length := by
  induction x using firstWord.induct with
  | case1 b xs ih => simp only [firstWord, restWord, List.length_cons]; omega
  | case2 x h =>
    cases x with
    | nil => decide
    | cons b xs =>
      cases b with
      | false => simp [firstWord, restWord]
      | true =>
        cases xs with
        | nil => decide
        | cons a xs => exact (h a xs rfl).elim

private theorem head_tail_cost (b : Bool) (x : List Bool) :
    (WordList.cons (ratHeadW (b :: x)) []).length + 8 * (ratTailW (b :: x)).length ≤
      8 * (b :: x).length := by
  have h := prefix_budget x
  have h' := prefix_budget (restWord x)
  simp only [ratHeadW, ratTailW, List.tail_cons, ← pairBits_eq, WordList.cons, pairBits_length,
    List.length_cons, List.length_nil]
  omega

private theorem step_nonempty (b : Bool) (x acc : List Bool) :
    streamStep ratHeadW ratTailW (pairBits (b :: x, acc)) =
      pairBits (ratTailW (b :: x), WordList.cons (ratHeadW (b :: x)) acc) := by
  simp [streamStep, extractPrefix_pairBits, discardPrefix_pairBits]

private theorem step_empty (acc : List Bool) :
    streamStep ratHeadW ratTailW (pairBits ([], acc)) = pairBits ([], acc) := by
  simp [streamStep, extractPrefix_pairBits]

private theorem iterate_budget (n : ℕ) (x acc : List Bool) :
    ((streamStep ratHeadW ratTailW)^[n] (pairBits (x, acc))).length ≤
      8 * x.length + 1 + acc.length := by
  induction n generalizing x acc with
  | zero => simp only [Function.iterate_zero_apply, pairBits_length]; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases x with
    | nil => rw [step_empty]; exact ih [] acc
    | cons b x =>
      rw [step_nonempty]
      apply (ih _ _).trans
      have hh := head_tail_cost b x
      simp only [WordList.cons, List.length_cons, pairBits_length, List.length_nil] at hh ⊢
      omega

private theorem iterate_result (n : ℕ) (x : List Bool) (acc : List (List Bool)) (hx : x.length ≤ n) :
    (streamStep ratHeadW ratTailW)^[n] (pairBits (x, WordList.encode acc)) =
    pairBits ([], WordList.encode ((ratItemsFuel n x).reverse ++ acc)) := by
  induction n generalizing x acc with
  | zero =>
    have : x = [] := List.length_eq_zero_iff.mp (by omega)
    subst x
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases x with
    | nil =>
      rw [step_empty, ih [] acc (by simp)]
      cases n <;> rfl
    | cons b x =>
      have ht : (ratTailW (b :: x)).length ≤ n := by
        have h := prefix_budget x
        have h' := prefix_budget (restWord x)
        simp only [ratTailW, List.tail_cons, List.length_cons] at *
        omega
      rw [step_nonempty, show WordList.cons (ratHeadW (b :: x)) (WordList.encode acc) =
        WordList.encode (ratHeadW (b :: x) :: acc) from rfl, ih _ _ ht]
      simp only [ratItemsFuel, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem distanceStream_spec (x : List Bool) :
    streamWords ratHeadW ratTailW x = WordList.encode (ratItems x) := by
  unfold streamWords
  rw [BoundedIteration.polynomialRun_eq, Polynomial.eval_X]
  · have hl : x.length ≤ (pairBits (x, [])).length := by rw [pairBits_length]; simp; omega
    have hit := iterate_result (pairBits (x, [])).length x [] hl
    change (streamStep ratHeadW ratTailW)^[(pairBits (x, [])).length] (pairBits (x, [])) = _ at hit
    rw [hit, List.append_nil, discardPrefix_pairBits, WordList.reverse_encode,
      List.reverse_reverse]
    simp [pairBits_length, ratItems]
  · intro j _
    apply (iterate_budget j x []).trans
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      pairBits_length, List.length_nil]
    omega

#print axioms distanceStream_spec

end KMeansRuntime.Guess
