import ClaudeFieldLib
import OAI.Combinatorics.KMedianRecovery.Sampling.SeedTensor

/-!
# The segment shape of the sampler's seed, from the query-list machine

OpenAI's pinned Lean 4.34.1 only. The sampler (`samplerRun_frame` of `ClaudeSamplerMachine`,
`samplerRun_frame_segment` of `ClaudeAnswerCompose`) reads the shape word
`shapeM e = BinarySeed.shape [gs.length, M]`. Here `gsM e = WordList.encode gs` is the word list of
the query words and `M` is the number of seed bits per query. Both numbers are written in unary.

* `shapeOf gsM P e`: the shape word built from the query-list function `gsM` and a polynomial `P`,
  with `M = P.eval |e|`.
* `shapeOf_computes`: a machine for it, from a machine for `gsM`. The unary word of `P.eval |e|`
  comes from OpenAI's `PolynomialCounter`.
* `shapeOf_eq`: on an instance word `e` with `gsM e = WordList.encode gs`, it is
  `BinarySeed.shape [gs.length, P.eval e.length]`.

So `shapeM := shapeOf gsM P` meets the sampler's shape hypothesis with `M = P.eval |e|`. On Lean
4.20.1 the number of bits per query is `segLength A K N`, a polynomial in `N` (the same formula as
`seedLengthP` of `ClaudeSamplerBridge`, without its first factor).
-/

namespace KMeansRuntime.Hard
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansLP.FieldMachines

private theorem copies_true (n : ℕ) :
    RepeatedAppend.copies n [true] = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [RepeatedAppend.copies, ih, List.replicate_succ']

/-- The shape word: the number of query words of `gsM e` and `P.eval |e|`, in unary. -/
noncomputable def shapeOf (gsM : List Bool → List Bool) (P : Polynomial ℕ) (e : List Bool) :
    List Bool :=
  WordList.cons (lenUnary (gsM e)) (WordList.cons (List.replicate (P.eval e.length) true) [])

/-- The machine of the shape word, from a machine for the query list. -/
noncomputable def shapeOf_computes {gsM : List Bool → List Bool} (hg : PolyComputes gsM)
    (P : Polynomial ℕ) : PolyComputes (shapeOf gsM P) := by
  have hr := UnaryResources.copy_computes (PolynomialCounter.choose P).computes
    (const_computes [true])
  have h := WordList.cons_computes (lenUnary_computes hg)
    (WordList.cons_computes hr (const_computes []))
  convert h using 1
  funext e
  rw [shapeOf, copies_true, (PolynomialCounter.choose P).word_length]

/-- **The shape word on an instance word**: the sampler's shape hypothesis, with `M = P.eval |e|`. -/
theorem shapeOf_eq {gsM : List Bool → List Bool} (P : Polynomial ℕ) (e : List Bool)
    (gs : List (List Bool)) (hgs : gsM e = WordList.encode gs) :
    shapeOf gsM P e = BinarySeed.shape [gs.length, P.eval e.length] := by
  simp only [shapeOf, hgs, lenUnary_encode, BinarySeed.shape, List.map_cons, List.map_nil,
    WordList.encode]

#print axioms copies_true
#print axioms shapeOf
#print axioms shapeOf_computes
#print axioms shapeOf_eq

end KMeansRuntime.Hard
