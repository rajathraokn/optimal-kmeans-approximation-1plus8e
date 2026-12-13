import ClaudeGuessSource
import ClaudeQueryInput

/-!
# The finishing step of the randomized algorithm: toolchain-neutral word function

Same-source file, checked with OpenAI's pinned Lean 4.34.1 and with the project's Lean 4.20.1.
It imports only the same-source files `ClaudeGuessSource` (and through it `ClaudeHardWord`,
`ClaudeHardSource`, `ClaudeWordFormat`, `ClaudeSamplerSource`) and `ClaudeQueryInput` (for the
rationals `ℚ`).

After the sampler has collected one answer per query, the randomized program returns
`finishTable I.d I.clients I.facilities I.k t c answers` (`RandomizedAlgorithm`): the exact-budget
reduction `qExact` (`RationalBudget`) run with the restricted solver that answers a restriction `G`
by `restrictedSelection` and, on hard restrictions, by the collected answer of `G`
(`tableAnswer`, `RandomQueries`). The finishing word function `finishWord t c` reads the word list
of the coded answers `pairWord (queryCode I G) (mask A)` and writes the mask of this set.

Representation.

* A set of sites is its mask, a list of `n` bits. `bit m i` reads bit `i`; `idxs m` lists the set
  sites in increasing order (the order of `Finset.sort`). `mOfFn n p` is the mask of a predicate,
  and the set operations (`mUnion`, `mDiff`, `mErase`, `mInsert`, `mFilter`, `mOfList`, `mImage`)
  are written with it.
* Distances are exact rationals: `ratOf` reads a distance item as OpenAI's
  `BinaryRational.decode` does, and `minQ` is OpenAI's `RationalMin.minimum`, so OpenAI's rational
  machines (`RatOps`, `RationalMin`, `RationalArray.sumWords`) apply.
* `cheapW` copies the project's `cheapest`; `pickW` its `sortedPick`.
* `costW` is `rationalCost`: the sum over the clients of the squared distance to the nearest
  center. `eraseW`, `isoW`, `chooseW` are `qErase`, `qIsolation`, `qChoose` of `rationalChoices`;
  `localW`, `atPrefixW`, `candW` are `Using.localOutput`, `Using.atPrefix`, `Using.candidates`;
  `padW`, `selW`, `validW`, `lookupW`, `rawW`, `exactW` are `orderedPad`, `restrictedSelection`,
  `validCenters`, `tableAnswer`, `qRaw`, `qExact`.
* `itemsW` decodes a word list (`listWord`). `finishWord t c ws` reads the instance from the first
  query code (each query code carries the whole instance word): `n` is the length of its
  restriction mask, the budget, the client and facility masks are the readers of `ClaudeHardWord`,
  the distances are the items `distAt` of `ClaudeGuessSource`, and the guesses are those of
  `guessWord` (`alphabetOf`, `maskOf`).

`ClaudeFinishBridge` (Lean 4.20.1) proves that on the coded answers of every instance this is the
mask of `finishTable`.
-/

namespace KMeansRuntime.Finish
open KMeansRuntime.Format KMeansRuntime.Hard KMeansRuntime.Guess

/-! ## Exact rational distances -/

/-- The rational of a binary rational item (sign and magnitude, then denominator): OpenAI's
`BinaryRational.decode`. -/
def ratOf (w : List Bool) : ℚ := mkRat (signedValue (firstWord w)) (bitsValue (restWord w))

/-- The least entry of a list of rationals, zero for the empty list: OpenAI's
`RationalMin.minimum`. -/
def minQ (qs : List ℚ) : ℚ := qs.foldl min (qs.head?.getD 0)

/-! ## Masks -/

/-- Bit `i` of a mask (`false` beyond its end). -/
def bit (m : List Bool) (i : Nat) : Bool := (m[i]?).getD false

/-- The set sites of a mask, in increasing order. -/
def idxs (m : List Bool) : List Nat := (List.range m.length).filter (bit m)

/-- The mask of `n` bits of a predicate. -/
def mOfFn (n : Nat) (p : Nat → Bool) : List Bool := (List.range n).map p

def mUnion (n : Nat) (a b : List Bool) : List Bool := mOfFn n (fun i => bit a i || bit b i)

def mDiff (n : Nat) (a b : List Bool) : List Bool := mOfFn n (fun i => bit a i && !bit b i)

def mErase (n : Nat) (a : List Bool) (j : Nat) : List Bool :=
  mOfFn n (fun i => bit a i && !(i == j))

def mInsert (n : Nat) (a : List Bool) (j : Nat) : List Bool :=
  mOfFn n (fun i => bit a i || i == j)

def mFilter (n : Nat) (a : List Bool) (p : Nat → Bool) : List Bool :=
  mOfFn n (fun i => bit a i && p i)

/-- The mask of the sites of a list. -/
def mOfList (n : Nat) (l : List Nat) : List Bool := mOfFn n (fun i => l.contains i)

/-- The mask of the image of a list of sites. -/
def mImage (n : Nat) (l : List Nat) (f : Nat → Nat) : List Bool :=
  mOfFn n (fun j => l.any (fun i => f i == j))

/-- The number of set sites. -/
def mCard (a : List Bool) : Nat := (idxs a).length

/-- Inclusion. -/
def mSubset (a b : List Bool) : Bool := (idxs a).all (bit b)

/-! ## Selection and costs -/

/-- Copy of the project's `cheapest`. -/
def cheapW {σ : Type} (price : σ → ℚ) : List σ → Option σ
  | [] => none
  | a :: xs => match cheapW price xs with
      | none => some a
      | some b => if price a ≤ price b then some a else some b

/-- `sortedPick`: a cheapest set site, `fb` if there is none. -/
def pickW (s : List Bool) (price : Nat → ℚ) (fb : Nat) : Nat :=
  (cheapW price (idxs s)).getD fb

/-- `rationalCost d C S`: the sum over the clients of the squared distance to the nearest center,
zero for no centers. -/
def costW (d : Nat → Nat → ℚ) (c s : List Bool) : ℚ :=
  if (idxs s).isEmpty then 0
  else ((idxs c).map (fun j => minQ ((idxs s).map (d j)) ^ 2)).sum

/-- `qErase`: remove a center whose removal is cheapest. -/
def eraseW (n : Nat) (d : Nat → Nat → ℚ) (c t : List Bool) : List Bool :=
  match idxs t with
  | [] => t
  | i0 :: _ => mErase n t (pickW t (fun i => costW d c (mErase n t i)) i0)

/-- `qIsolation`: the distance from `i` to the nearest other center, zero if there is none. -/
def isoW (n : Nat) (d : Nat → Nat → ℚ) (t : List Bool) (i : Nat) : ℚ :=
  if (idxs (mErase n t i)).isEmpty then 0 else minQ ((idxs (mErase n t i)).map (d i))

/-- `qChoose`: the replacement of center `i`. -/
def chooseW (n : Nat) (d : Nat → Nat → ℚ) (c f v t : List Bool) (i : Nat) : Nat :=
  pickW (mFilter n f (fun g => decide (12 * d i g < isoW n d t i)))
    (fun g => costW d (mFilter n c (fun j => decide (3 * d i j < isoW n d t i)))
      (mInsert n v g)) i

/-- `Using.localOutput`. -/
def localW (n : Nat) (d : Nat → Nat → ℚ) (c f t u v : List Bool) : List Bool :=
  mUnion n v (mImage n (idxs (mDiff n t u)) (chooseW n d c f v t))

/-- `Using.atPrefix`. -/
def atPrefixW (n : Nat) (d : Nat → Nat → ℚ) (c f t : List Bool) (depth : Nat) :
    List (List Bool) :=
  t :: (pairList (guessList (idxs t) depth) (guessList (idxs f) depth)).map
    (fun p => localW n d c f t (mOfList n p.1) (mOfList n p.2))

/-- `Using.candidates`. -/
def candW (n : Nat) (d : Nat → Nat → ℚ) (c f : List Bool) (depth : Nat) :
    Nat → List Bool → List (List Bool)
  | 0, t => atPrefixW n d c f t depth
  | s + 1, t => atPrefixW n d c f t depth ++ candW n d c f depth s (eraseW n d c t)

/-- `orderedPad`. -/
def padW (n : Nat) (f s : List Bool) (k : Nat) : List Bool :=
  mUnion n s (mOfList n ((idxs (mDiff n f s)).take (k - mCard s)))

/-- `restrictedSelection` with the selected set `a`. -/
def selW (n : Nat) (c g : List Bool) (k : Nat) (a : List Bool) : List Bool :=
  if decide (mCard g ≤ k) then g
  else if mSubset c g && decide (mCard c ≤ k) then padW n g c k else a

/-- `validCenters`. -/
def validW (f : List Bool) (k : Nat) (s : List Bool) : Bool :=
  !(idxs s).isEmpty && mSubset s f && decide (mCard s ≤ k)

/-- `tableAnswer` on the masks of the keys. -/
def lookupW (key : List Bool) : List (List Bool × List Bool) → Option (List Bool)
  | [] => none
  | p :: rest => if p.1 == key then some p.2 else lookupW key rest

/-- `qRaw` with the restricted solver of the collected answers `ans`. -/
def rawW (n : Nat) (d : Nat → Nat → ℚ) (c : List Bool) (k depth s : Nat)
    (ans : List (List Bool × List Bool)) (e : List Bool) : List (List Bool) :=
  (guessList (alphabetOf e) depth).flatMap (fun w =>
    if (idxs (maskOf e w)).isEmpty then []
    else candW n d c (maskOf e w) depth s
      (selW n c (maskOf e w) k ((lookupW (maskOf e w) ans).getD (mOfFn n (fun _ => false)))))

/-- `qExact` with the restricted solver of the collected answers `ans`. -/
def exactW (n : Nat) (d : Nat → Nat → ℚ) (c f : List Bool) (k depth s : Nat)
    (ans : List (List Bool × List Bool)) (e : List Bool) : List Bool :=
  match cheapW (costW d c) ((rawW n d c k depth s ans e).filter (validW f k)) with
  | none => mOfFn n (fun _ => false)
  | some S => padW n f S k

/-! ## Reading the coded answers -/

/-- The words of a word list, with at most `m` steps. -/
def itemsFuel : Nat → List Bool → List (List Bool)
  | 0, _ => []
  | m + 1, true :: rest => firstWord rest :: itemsFuel m (restWord rest)
  | _ + 1, _ => []

/-- The words of a word list (`listWord`). -/
def itemsW (ws : List Bool) : List (List Bool) := itemsFuel ws.length ws

/-- **The finishing word function.** On the word list of the coded answers
`pairWord (queryCode I G) (mask A)`, read the instance from the first query code and write the mask
of the exact-budget reduction with depth `t` and allowance `c` run on the restricted solver of the
collected answers. -/
def finishWord (t c : Nat) (ws : List Bool) : List Bool :=
  let xs := itemsW ws
  let q := firstWord (xs.head?.getD [])
  let e := metricWord q
  exactW (restrictionWord q).length (fun a b => ratOf (distAt e a b)) (clientWord q)
    (facilityWord q) (bitsValue (budgetWord q)) t c
    (xs.map (fun x => (restrictionWord (firstWord x), restWord x))) e

#print axioms ratOf
#print axioms minQ
#print axioms cheapW
#print axioms costW
#print axioms chooseW
#print axioms candW
#print axioms exactW
#print axioms itemsW
#print axioms finishWord

end KMeansRuntime.Finish
