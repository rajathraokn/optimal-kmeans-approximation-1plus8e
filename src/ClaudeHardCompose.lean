import ClaudeHardMachine
import ClaudeHardWord
import ClaudeFormatCompose

/-!
# The hard machines compute the same-source hard test and empty answer

OpenAI's pinned Lean 4.34.1. The machines of `ClaudeHardMachine` compute `hardOf` and `easyOf`,
written with OpenAI's readers. With the identifications of `ClaudeFormatCompose`, these are the
same-source functions `hardWord` and `easyWord` of `ClaudeHardWord`, on every word.

* `value_eq`, `takeWords_eq`, `dropWords_eq`: the readers of OpenAI and of `ClaudeFieldLib` are the
  same-source copies.
* `hardOf_eq`, `easyOf_eq`: `hardOf = hardWord`, `easyOf = easyWord`.
* `hardWord_computes`, `easyWord_computes`: polynomial-time machines for `hardWord` and `easyWord`.
* `hardB_eq`, `easyM_eq`: the sampler's hard test and easy answer for `ctxM := id` are `hardWord`
  and `easyWord` of the second word of the pair.
-/

namespace KMeansRuntime.Hard
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open KMeansRuntime.Format KMeansLP.FieldMachines

theorem value_eq : BinaryArithmetic.value = bitsValue := by
  funext l
  induction l with
  | nil => rfl
  | cons b bs ih => simp only [BinaryArithmetic.value, bitsValue, ih]

theorem takeWords_eq : UnaryTake.takeWords = takeWord := by
  funext p
  simp only [UnaryTake.takeWords, takeWord, extractPrefix_eq, discardPrefix_eq]

theorem dropWords_eq : KMeansLP.FieldMachines.dropWords = dropWord := by
  funext p
  simp only [KMeansLP.FieldMachines.dropWords, dropWord, extractPrefix_eq, discardPrefix_eq]

/-- **The hard machine computes the same-source hard test**, on every word. -/
theorem hardOf_eq : hardOf = hardWord := by
  funext w
  simp only [hardOf, hardWord, kOf, clientMaskOf, facilitiesOf, facMaskOf, bodyOf, metricOf,
    budgetWord, clientWord, facilityWord, restrictionWord, bodyWord, metricWord, value_eq,
    takeWords_eq, dropWords_eq, extractPrefix_eq, discardPrefix_eq, pairBits_eq]

/-- The empty-answer machine computes the same-source empty answer, on every word. -/
theorem easyOf_eq : easyOf = easyWord := by
  funext w
  simp only [easyOf, easyWord, facMaskOf, restrictionWord, discardPrefix_eq]

/-- **A polynomial-time machine for the same-source hard test.** -/
noncomputable def hardWord_computes : PolyComputes (fun w => [hardWord w]) := by
  have h := hardOf_computes
  simp only [hardOf_eq] at h
  exact h

/-- A polynomial-time machine for the same-source empty answer. -/
noncomputable def easyWord_computes : PolyComputes easyWord := by
  have h := easyOf_computes
  simp only [easyOf_eq] at h
  exact h

/-- The sampler's hard test for `ctxM := id` is the same-source hard test of the second word. -/
theorem hardB_eq (y : List Bool) : hardB y = hardWord (restWord y) := by
  rw [hardB, hardOf_eq, discardPrefix_eq]

/-- The sampler's easy answer for `ctxM := id` is the same-source empty answer of the second
word. -/
theorem easyM_eq (y : List Bool) : easyM y = easyWord (restWord y) := by
  rw [easyM, easyOf_eq, discardPrefix_eq]

#print axioms value_eq
#print axioms takeWords_eq
#print axioms dropWords_eq
#print axioms hardOf_eq
#print axioms easyOf_eq
#print axioms hardWord_computes
#print axioms easyWord_computes
#print axioms hardB_eq
#print axioms easyM_eq

end KMeansRuntime.Hard
