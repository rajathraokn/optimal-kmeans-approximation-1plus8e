import GuessEnumerationMachine
import GuessDistanceReader
import ClaudeFieldEntryMachine

/-! A polynomial-time binary machine for the entire query list at each fixed guess depth.
The common word function is `guessWord`, identified on metric inputs by
`ClaudeGuessBridge.guessWord_encode` on the project toolchain. -/

set_option maxHeartbeats 1500000

namespace KMeansRuntime.Guess

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic KMeansLP.FieldMachines KMeansRuntime.Format KMeansRuntime.Hard

private noncomputable def after {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) := hf.comp hg

private noncomputable def context (e : List Bool) := ctxOf (fullWord e)
private noncomputable def context_computes : PolyComputes context := by
  unfold context
  exact after ctxOf_computes fullWord_computes

private theorem context_dist (e : List Bool) (a b : ℕ) :
    distW (context e) (pairBits (a.bits, b.bits)) = distAt e a b := by
  have hh : ratHead = ratHeadW := by
    funext w
    simp only [ratHead, ratHeadW, hdB, pairBits_eq, extractPrefix_eq, discardPrefix_eq]
  have ht : ratTail = ratTailW := by
    funext w
    simp only [ratTail, ratTailW, discardPrefix_eq]
  have hm (w : List Bool) : matrixWordOf w = matrixWord w := by
    simp only [matrixWordOf, matrixWord, facMaskOf, bodyOf, bodyWord, metricOf, metricWord,
      pairBits_eq, dropWords_eq, extractPrefix_eq, discardPrefix_eq]
  have hf : ctxFlat (context e) = WordList.encode (itemsOf e) := by
    simp only [context, ctxFlat, ctxOf, discardPrefix_pairBits, flatOf, hh, ht, hm,
      distanceStream_spec, itemsOf]
  have hn : ctxN (context e) = firstWord e := by
    change extractPrefix (discardPrefix (discardPrefix (ctxOf (fullWord e)))) = firstWord e
    rw [ctxOf, discardPrefix_pairBits, discardPrefix_pairBits, extractPrefix_pairBits]
    change extractPrefix (extractPrefix (pairBits (e, unaryN e))) = firstWord e
    rw [extractPrefix_pairBits, extractPrefix_eq]
  rw [distW, hf, hn, extractPrefix_pairBits, discardPrefix_pairBits, value_bits, value_bits,
    WordList.Lookup.run_encode, distAt, value_eq]

private theorem le_items (u v : List Bool) :
    BinaryRational.leWords (pairBits (u, v)) = [itemLe u v] := by
  simp only [BinaryRational.leWords, BinaryRational.leftNum, BinaryRational.rightNum,
    BinaryRational.leftDen, BinaryRational.rightDen, BinaryRational.numerator,
    BinaryRational.denominator, extractPrefix_pairBits, discardPrefix_pairBits]
  simp only [Signed.decode,
    Signed.sign, Signed.mag, itemLe, signedValue, extractPrefix_eq, discardPrefix_eq, value_eq]
  rfl

/-- At site j, test a guessed pair (a,b) by comparing d(a,b) with d(a,j). -/
private noncomputable def compareEntry (y : List Bool) : List Bool :=
  let ctx := extractPrefix (extractPrefix y)
  let j := discardPrefix (extractPrefix y)
  let ab := discardPrefix y
  BinaryRational.leWords (pairBits (distW ctx ab,
    distW ctx (pairBits (extractPrefix ab, j))))

attribute [local irreducible] distW BinaryRational.leWords extractPrefix discardPrefix pairBits

private noncomputable def compareEntry_computes : PolyComputes compareEntry := by
  have hc := after extractPrefix_computes extractPrefix_computes
  have hj := after discardPrefix_computes extractPrefix_computes
  have ha := after extractPrefix_computes discardPrefix_computes
  unfold compareEntry
  exact after BinaryRational.leWords_computes
    ((distW_computes hc discardPrefix_computes).pair (distW_computes hc (ha.pair hj)))

private noncomputable def miss (y : List Bool) : List Bool :=
  if hdB (compareEntry y) then [] else [true]

private noncomputable def miss_computes : PolyComputes miss :=
  (hdB_computes compareEntry_computes).cond (const_computes []) (const_computes [true])

private def keep (e : List Bool) (j : ℕ) (ab : ℕ × ℕ) :=
  itemLe (distAt e ab.1 ab.2) (distAt e ab.1 j)

private theorem miss_spec (e : List Bool) (j : ℕ) (ab : ℕ × ℕ) :
    miss (pairBits (pairBits (context e, j.bits), letterWord ab)) =
      (if keep e j ab then [] else [true]) := by
  simp only [miss, compareEntry, letterWord, extractPrefix_pairBits, discardPrefix_pairBits,
    context_dist, le_items, hdB, List.head?_cons, Option.getD_some, keep]
  rfl

private theorem no_misses {α : Type*} (p : α → Bool) (g : List α) :
    decide ((g.map (fun x => if p x then ([] : List Bool) else [true])).flatten = []) = g.all p := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    rw [List.all_cons, List.map_cons, List.flatten_cons]
    cases h : p a
    · rfl
    · simpa only [ite_true, List.nil_append, Bool.true_and] using ih

private noncomputable def allAt (y : List Bool) : Bool :=
  decide (concatWords (WordList.mapWith miss y) = [])

private noncomputable def allAt_computes : PolyComputes (fun y => [allAt y]) :=
  after isEmpty_computes (concatWords_computes (WordList.mapWith_computes miss_computes))

private theorem allAt_spec (e : List Bool) (j : ℕ) (g : List (ℕ × ℕ)) :
    allAt (pairBits (pairBits (context e, j.bits), encodeGuess g)) = g.all (keep e j) := by
  simp only [allAt, encodeGuess, WordList.mapWith_encode, concatWords_encode, List.map_map,
    Function.comp_def, miss_spec, no_misses]

private noncomputable def siteOp (y : List Bool) : List Bool :=
  let ctxGuess := extractPrefix y
  let jb := discardPrefix y
  if hdB (discardPrefix jb) then
    [allAt (pairBits (pairBits (extractPrefix ctxGuess, extractPrefix jb), discardPrefix ctxGuess))]
  else [false]

private noncomputable def siteOp_computes : PolyComputes siteOp := by
  have hc := after extractPrefix_computes extractPrefix_computes
  have hj := after extractPrefix_computes discardPrefix_computes
  have hg := after discardPrefix_computes extractPrefix_computes
  have hb := hdB_computes (after discardPrefix_computes discardPrefix_computes)
  exact hb.cond (after allAt_computes ((hc.pair hj).pair hg)) (const_computes [false])

private theorem siteOp_spec (e : List Bool) (g : List (ℕ × ℕ)) (j : ℕ) (b : Bool) :
    siteOp (pairBits (pairBits (context e, encodeGuess g), pairBits (j.bits, [b]))) =
      [b && g.all (keep e j)] := by
  cases b <;> simp [siteOp, hdB, extractPrefix_pairBits, discardPrefix_pairBits, allAt_spec]

private noncomputable def siteList (m : List Bool) : List Bool :=
  WordList.Zip.run (pairBits (WordList.Indices.run (explode m), explode m))

attribute [local irreducible] WordList.Indices.run WordList.Zip.run explode

private noncomputable def siteList_computes : PolyComputes siteList := by
  have hm := explode_computes id_computes
  unfold siteList
  exact after WordList.Zip.run_computes ((after WordList.Indices.run_computes hm).pair hm)

private theorem siteList_spec (m : List Bool) :
    siteList m = WordList.encode (((List.range m.length).zip m).map
      (fun p => pairBits (p.1.bits, [p.2]))) := by
  simp only [siteList, explode_eq, WordList.Indices.run_encode, List.length_map,
    WordList.Zip.run_encode, List.zip_map, List.map_map, Function.comp_def, Prod.map]

/-- Maps a restriction guess to its full query word, retaining facility order. -/
private noncomputable def queryOf (y : List Bool) : List Bool :=
  let e := extractPrefix y
  pairBits (e, concatWords (WordList.mapWith siteOp
    (pairBits (pairBits (context e, discardPrefix y), siteList (facMask e)))))

private noncomputable def queryOf_computes : PolyComputes queryOf := by
  have hc := (after context_computes extractPrefix_computes).pair discardPrefix_computes
  have hm := after siteList_computes (after facMask_computes extractPrefix_computes)
  unfold queryOf
  exact extractPrefix_computes.pair (concatWords_computes (after
    (WordList.mapWith_computes siteOp_computes) (hc.pair hm)))

private theorem queryOf_spec (e : List Bool) (g : List (ℕ × ℕ)) :
    queryOf (pairBits (e, encodeGuess g)) = pairWord e (maskOf e g) := by
  have singles {α β : Type} (f : α → β) (xs : List α) :
      (xs.map (fun x => [f x])).flatten = xs.map f := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
  rw [queryOf, extractPrefix_pairBits, discardPrefix_pairBits, siteList_spec,
    WordList.mapWith_encode, concatWords_encode, List.map_map]
  simp only [Function.comp_def, siteOp_spec, singles]
  rw [pairBits_eq]
  rfl

/-- The sampler's restriction-query list can be generated from the instance in binary
polynomial time for each fixed depth. No promise about the input word is required. -/
noncomputable def guessWord_computes (t : ℕ) : PolyComputes (guessWord t) := by
  have h := after (WordList.mapWith_computes queryOf_computes) (id_computes.pair (guessRows_computes t))
  convert h using 1
  funext e
  simp only [id_eq, guessRows_spec, WordList.mapWith_encode, List.map_map, Function.comp_def,
    queryOf_spec]
  rw [wordListEncode_eq]
  rfl

#print axioms guessWord_computes

end KMeansRuntime.Guess
