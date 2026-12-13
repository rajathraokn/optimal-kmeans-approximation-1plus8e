import ClaudeSamplerSource

/-!
# OpenAI's word formats: toolchain-neutral copies

Same-source file, checked with OpenAI's pinned Lean 4.34.1 and with the project's Lean 4.20.1.
It imports only `ClaudeSamplerSource`.

OpenAI's machines read and write pairs and lists of words in fixed formats. The copies below let
the Lean 4.20.1 side name these formats. `ClaudeFormatCompose` (Lean 4.34.1) proves each copy equal
to OpenAI's definition.

* `pairWord x y` is OpenAI's `pairBits (x, y)` (`Model.lean`): every bit of `x` preceded by `true`,
  then `false`, then `y`. It is the project's frame of `x` followed by `y` (`pairWord_eq_frame`),
  so the framed instance word `frameWord e ++ bits` of the randomized target is `pairWord e bits`.
* `listWord ws` is OpenAI's `WordList.encode` (`LengthPolynomial.lean`).
* `firstWord` and `restWord` are OpenAI's `extractPrefix` and `discardPrefix`. They split a pair
  (`firstWord_pairWord`, `restWord_pairWord`).
-/

namespace KMeansRuntime.Format

/-- OpenAI's `pairBits (x, y)`. -/
def pairWord (x y : List Bool) : List Bool := x.flatMap (fun b => [true, b]) ++ [false] ++ y

/-- OpenAI's `WordList.encode`. -/
def listWord : List (List Bool) → List Bool
  | [] => []
  | w :: ws => true :: pairWord w (listWord ws)

/-- OpenAI's `extractPrefix`. -/
def firstWord : List Bool → List Bool
  | true :: b :: bits => b :: firstWord bits
  | _ => []

/-- OpenAI's `discardPrefix`. -/
def restWord : List Bool → List Bool
  | true :: _ :: bits => restWord bits
  | true :: [] => []
  | false :: bits => bits
  | [] => []

theorem pairWord_cons (b : Bool) (x y : List Bool) :
    pairWord (b :: x) y = true :: b :: pairWord x y := by
  simp [pairWord, List.flatMap_cons]

theorem pairWord_nil (y : List Bool) : pairWord [] y = false :: y := by
  simp [pairWord]

/-- A pair is the project's frame of its first word followed by its second word. -/
theorem pairWord_eq_frame (x y : List Bool) : pairWord x y = Sampler.frameWord x ++ y := by
  induction x with
  | nil => simp [pairWord_nil, Sampler.frameWord]
  | cons b x ih => simp [pairWord_cons, Sampler.frameWord, ih]

theorem firstWord_pairWord (x y : List Bool) : firstWord (pairWord x y) = x := by
  induction x with
  | nil => simp [pairWord_nil, firstWord]
  | cons b x ih => simp [pairWord_cons, firstWord, ih]

theorem restWord_pairWord (x y : List Bool) : restWord (pairWord x y) = y := by
  induction x with
  | nil => simp [pairWord_nil, restWord]
  | cons b x ih => simp [pairWord_cons, restWord, ih]

#print axioms pairWord_eq_frame
#print axioms firstWord_pairWord
#print axioms restWord_pairWord

end KMeansRuntime.Format
