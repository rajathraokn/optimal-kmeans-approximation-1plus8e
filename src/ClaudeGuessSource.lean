import ClaudeHardWord

/-!
# The query list of the exact-budget reduction: toolchain-neutral word function

Same-source file, checked with OpenAI's pinned Lean 4.34.1 and with the project's Lean 4.20.1.
It imports only `ClaudeHardWord` (and through it `ClaudeHardSource`, `ClaudeWordFormat` and
`ClaudeSamplerSource`), so it uses Lean's core library only.

The sampler asks one query per restriction of the project's query list
`queryList I.d I.facilities t = (guesses (F.sort ×ˢ F.sort) t).map (qRestricted I.d I.facilities)`
(`RandomQueries`), coded as `queryCode I G = pairWord I.encode (mask G)`. The word function
`guessWord t` computes the word list of these query codes from the instance word `e = I.encode`
alone. It is written with the word readers of `ClaudeWordFormat` and `ClaudeHardWord`, and it
mirrors, on every word, the machine of `ClaudeGuessMachine` (Lean 4.34.1):

* `unaryN e`: the number `n = bitsValue (firstWord e)` in unary, cut at the length of `e`. On an
  instance word it is the mask of all sites, so `fullWord e = pairWord e (unaryN e)` is the query
  code of the full restriction, and the readers of `ClaudeHardWord` apply to it.
* `facMask e`: the facility mask (`facilityWord` of the full query code).
* `matrixWord`: the distance words, the body after the two masks.
* `ratItems`: reads the distance words one by one into binary rationals `ratHeadW`, in OpenAI's
  format (sign and magnitude, then denominator). `ratItemsFuel` makes one step per item; the
  number of steps `2·|x|+1` is the one of OpenAI's stream reader.
* `distAt e a b`: the item at position `n·a+b`, the distance `d a b` of a square table.
* `itemLe x y`: the exact comparison of two binary rationals by cross multiplication, the formula
  of OpenAI's `BinaryRational.leWords`.
* `facList e`: the facility indices in increasing order; `alphabetOf e` their pairs in the order of
  `List.product`; `guessList` copies `KMeansBudget.guesses`.
* `maskOf e g`: the mask of `qRestricted d F g`: bit `j` is set when `j` is a facility and
  `d a b ≤ d a j` for every pair `(a, b)` of the guess `g`.
* `guessWord t e`: the word list of the query codes `pairWord e (maskOf e g)`, one per guess of
  length at most `t`.

`ClaudeGuessBridge` (Lean 4.20.1) proves that on every instance word this is the word list of the
query codes of `queryList`. `ClaudeGuessMachine` (Lean 4.34.1) proves `PolyComputes (guessWord t)`
for every depth `t`.
-/

namespace KMeansRuntime.Guess
open KMeansRuntime.Format KMeansRuntime.Hard

universe u

/-- Copy of `KMeansBudget.guesses`: all words of length at most `t` over the alphabet. -/
def guessList {A : Type u} (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | t+1 => [] :: alphabet.flatMap (fun a => (guessList alphabet t).map (List.cons a))

/-- The pairs of two lists, first list outermost, in the order of `List.product`. -/
def pairList {A : Type u} (xs ys : List A) : List (A × A) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))

/-- The number `n` of sites, read in unary from the instance word: one bit per index `i < |e|`
with `i < n`, where `n` is the first framed number of `e`. -/
def unaryN (e : List Bool) : List Bool :=
  ((List.range e.length).map (fun i => if bitsValue (firstWord e) ≤ i then [] else [true])).flatten

/-- The query code of the full restriction, read from the instance word. -/
def fullWord (e : List Bool) : List Bool := pairWord e (unaryN e)

/-- The facility mask of the instance. -/
def facMask (e : List Bool) : List Bool := facilityWord (fullWord e)

/-- The distance words of a query code: the body without its two masks, whose length is twice
the length of the restriction mask. -/
def matrixWord (w : List Bool) : List Bool :=
  dropWord (pairWord (restWord w ++ restWord w) (bodyWord w))

/-- The first distance word of a stream, as OpenAI's binary rational: the sign followed by the
magnitude, paired with the denominator. -/
def ratHeadW (x : List Bool) : List Bool :=
  pairWord ((x.head?.getD false) :: firstWord x.tail) (firstWord (restWord x.tail))

/-- The stream without its first distance word. -/
def ratTailW (x : List Bool) : List Bool := restWord (restWord x.tail)

/-- The items of a stream of distance words, with at most `m` steps. -/
def ratItemsFuel : Nat → List Bool → List (List Bool)
  | 0, _ => []
  | _ + 1, [] => []
  | m + 1, b :: bs => ratHeadW (b :: bs) :: ratItemsFuel m (ratTailW (b :: bs))

/-- The items of a stream of distance words, with the `2·|x|+1` steps of OpenAI's stream
reader. -/
def ratItems (x : List Bool) : List (List Bool) := ratItemsFuel (2 * x.length + 1) x

/-- The distances of the instance, row by row, as binary rationals. -/
def itemsOf (e : List Bool) : List (List Bool) := ratItems (matrixWord (fullWord e))

/-- The integer of a signed word: sign bit, then little-endian magnitude (OpenAI's
`Signed.decode`). -/
def signedValue (w : List Bool) : Int :=
  if w.head?.getD false then -((bitsValue w.tail : Nat) : Int) else ((bitsValue w.tail : Nat) : Int)

/-- The exact comparison `x ≤ y` of two binary rationals, by cross multiplication (OpenAI's
`BinaryRational.leWords`). -/
def itemLe (x y : List Bool) : Bool :=
  decide (signedValue (firstWord x) * ((bitsValue (restWord y) : Nat) : Int) ≤
    signedValue (firstWord y) * ((bitsValue (restWord x) : Nat) : Int))

/-- The distance `d a b`: the item at position `n·a+b`. -/
def distAt (e : List Bool) (a b : Nat) : List Bool :=
  (itemsOf e)[bitsValue (firstWord e) * a + b]?.getD []

/-- The facility indices, in increasing order. -/
def facList (e : List Bool) : List Nat :=
  (List.range (facMask e).length).filter (fun i => (facMask e)[i]?.getD false)

/-- The alphabet of the guesses: the pairs of facility indices. -/
def alphabetOf (e : List Bool) : List (Nat × Nat) := pairList (facList e) (facList e)

/-- The mask of the restriction of a guess: site `j` is kept when it is a facility and
`d a b ≤ d a j` for every pair `(a, b)` of the guess. -/
def maskOf (e : List Bool) (g : List (Nat × Nat)) : List Bool :=
  ((List.range (facMask e).length).zip (facMask e)).map
    (fun p => p.2 && g.all (fun q => itemLe (distAt e q.1 q.2) (distAt e q.1 p.1)))

/-- **The query list as a word**: the word list of the query codes of the restrictions of all
guesses of length at most `t`. -/
def guessWord (t : Nat) (e : List Bool) : List Bool :=
  listWord ((guessList (alphabetOf e) t).map (fun g => pairWord e (maskOf e g)))

#print axioms guessList
#print axioms unaryN
#print axioms ratItems
#print axioms itemLe
#print axioms maskOf
#print axioms guessWord

end KMeansRuntime.Guess
