import ClaudeGuessSource
import ClaudeHardCompose

/-! Binary enumeration of the facility-pair guesses of the exact-budget reduction.
For a fixed depth the construction is a finite composition of polynomial-time
machines. The order and multiplicity of the resulting query list matter because
the sampler assigns successive seed segments in that order. -/

set_option maxHeartbeats 800000

namespace KMeansRuntime.Guess

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic KMeansLP.FieldMachines KMeansRuntime.Format KMeansRuntime.Hard

private noncomputable def after {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) := hf.comp hg

/-- The mask of all sites has one bit per index below the declared dimension.
Enumerating only up to the input length also bounds the machine on malformed words. -/
noncomputable def unaryN_computes : PolyComputes unaryN := by
  let op (y : List Bool) := if value (extractPrefix y) ≤ value (discardPrefix y) then [] else [true]
  have hop : PolyComputes op := by
    simpa only [op, decide_eq_true_eq] using (NatOps.le extractPrefix_computes discardPrefix_computes).cond
      (const_computes []) (const_computes [true])
  let ids (e : List Bool) := WordList.Indices.run (explode e)
  have hi : PolyComputes ids := after WordList.Indices.run_computes (explode_computes id_computes)
  let run (e : List Bool) := concatWords (WordList.mapWith op (pairBits (extractPrefix e, ids e)))
  have hr : PolyComputes run := concatWords_computes
    (after (WordList.mapWith_computes hop) (extractPrefix_computes.pair hi))
  convert hr using 1
  funext e
  simp only [run, ids, explode_eq, WordList.Indices.run_encode, List.length_map,
    WordList.mapWith_encode, concatWords_encode, List.map_map, op, Function.comp_def,
    extractPrefix_pairBits, discardPrefix_pairBits, value_bits]
  rw [value_eq, extractPrefix_eq]
  rfl

noncomputable def fullWord_computes : PolyComputes fullWord := id_computes.pair unaryN_computes

noncomputable def facMask_computes : PolyComputes facMask := by
  have h := after facilitiesOf_computes fullWord_computes
  convert h using 1
  funext e
  simp only [facMask, facilityWord, restrictionWord, bodyWord, metricWord, facilitiesOf,
    facMaskOf, bodyOf, metricOf, takeWords_eq, dropWords_eq, pairBits_eq, extractPrefix_eq,
    discardPrefix_eq]

def letterWord (ab : ℕ × ℕ) : List Bool := pairBits (ab.1.bits, ab.2.bits)

noncomputable def alphabetWord (e : List Bool) : List Bool :=
  let ids := maskIndices (facMask e)
  pairProduct (pairBits (ids, ids))

noncomputable def alphabetWord_computes : PolyComputes alphabetWord :=
  pairProduct_computes (maskIndices_computes facMask_computes) (maskIndices_computes facMask_computes)

theorem alphabetWord_spec (e : List Bool) :
    alphabetWord e = WordList.encode ((alphabetOf e).map letterWord) := by
  simp only [alphabetWord, maskIndices_eq, pairProduct_encode, alphabetOf, facList, pairList,
    List.product, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, letterWord]

/-- At the next depth prepend one letter to each shorter guess, keeping the
empty guess first. WordList.cons adds the element marker to the paired words. -/
noncomputable def guessRows : ℕ → List Bool → List Bool
  | 0, _ => WordList.encode [[]]
  | t+1, e =>
    WordList.encode [[]] ++ tagMap [true] (pairProduct (pairBits (alphabetWord e, guessRows t e)))

noncomputable def guessRows_computes : (t : ℕ) → PolyComputes (guessRows t)
  | 0 => const_computes _
  | t+1 => (const_computes _).append
      (tagMap_computes [true] (pairProduct_computes alphabetWord_computes (guessRows_computes t)))

def encodeGuess (g : List (ℕ × ℕ)) : List Bool := WordList.encode (g.map letterWord)

theorem guessRows_spec (t : ℕ) (e : List Bool) :
    guessRows t e = WordList.encode ((guessList (alphabetOf e) t).map encodeGuess) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [guessRows, alphabetWord_spec, ih, pairProduct_encode, tagMap_encode, ← WordList.encode_append]
    apply congrArg WordList.encode
    simp only [guessList, List.map_cons, List.singleton_append, List.cons.injEq,
      List.product, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, encodeGuess]
    exact ⟨rfl, rfl⟩

#print axioms guessRows_computes
#print axioms guessRows_spec
end KMeansRuntime.Guess
