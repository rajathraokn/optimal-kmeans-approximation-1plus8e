import ClaudeWordFormat
import ClaudeAnswerCompose

/-!
# OpenAI's word formats are the same-source copies

OpenAI's pinned Lean 4.34.1. The same-source copies of `ClaudeWordFormat` are OpenAI's
definitions, so a statement in the copies on Lean 4.20.1 is the statement about OpenAI's formats.

* `pairBits_eq`, `wordListEncode_eq`, `extractPrefix_eq`, `discardPrefix_eq`.
* `frameWord_eq_pairBits`: the framed instance word `frameWord e ++ bits` read by the sampler
  machine is `pairBits (e, bits)`, the input format of OpenAI's randomized algorithms
  (`BinaryRandomizedAlgorithm`).
-/

namespace KMeansRuntime.Format
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine

theorem pairBits_eq (x y : List Bool) : pairBits (x, y) = pairWord x y := rfl

theorem wordListEncode_eq : WordList.encode = listWord := by
  funext ws
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [WordList.encode, WordList.cons, listWord, ih, pairBits_eq]

theorem extractPrefix_eq : extractPrefix = firstWord := by
  funext w
  induction w using firstWord.induct with
  | case1 b bits ih => simp only [extractPrefix, firstWord, ih]
  | case2 x h => cases x with
    | nil => rfl
    | cons a t => cases a with
      | false => rfl
      | true => cases t with
        | nil => rfl
        | cons b bits => exact absurd rfl (h b bits)

theorem discardPrefix_eq : discardPrefix = restWord := by
  funext w
  induction w using restWord.induct with
  | case1 b bits ih => simp only [discardPrefix, restWord, ih]
  | case2 => rfl
  | case3 bits => rfl
  | case4 => rfl

/-- The framed instance word read by the sampler machine is OpenAI's pair of the instance word
and the seed. -/
theorem frameWord_eq_pairBits (e bits : List Bool) :
    Sampler.frameWord e ++ bits = pairBits (e, bits) := by
  rw [pairBits_eq, pairWord_eq_frame]

#print axioms pairBits_eq
#print axioms wordListEncode_eq
#print axioms extractPrefix_eq
#print axioms discardPrefix_eq
#print axioms frameWord_eq_pairBits

end KMeansRuntime.Format
