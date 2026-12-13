import ClaudeCentersPassSource
import ClaudeCentersMachine

/-!
# The machine of the pass test on the centers mask

OpenAI's pinned Lean 4.34.1 only. `passB` is a polynomial-time test (`passB_computes`) for the
same-source pass test `passWord` of `ClaudeCentersPassSource`: on the input
`pairBits (passCtxWord p, cm)` it is `passWord p cm` (`passB_ctx`, for every pass context and every
word, without hypotheses). On Lean 4.20.1, `ClaudeCentersPassBridge.passWord_plan` proves that
`passWord (passCtxOf G C d (k + c) (β * L))` on the mask of the centers of a plan is the project's
`trialPass`.

`fullCtxWord c p = pairBits (ctxWord c, passCtxWord p)` is one context word for the centers and the
pass test. On `pairBits (fullCtxWord c p, w)`, `centersFullM` writes `centersWord c w`
(`centersFullM_ctx`) and `passFullB` is `passWord p (centersWord c w)` (`passFullB_ctx`), for every
context whose client mask has `c.n` bits; these are the forms `centersM (pairBits (d g, v))` and
`passB (pairBits (d g, v))` used by the sampler.

* `pRestr`, ..., `pBound`, `pCm`: the fields of the input (`*_ctx`).
* `someB`, `insideB`, `fewB`, `eligB`: eligibility (`eligB_ctx`); `fewB` drops `k + c` bits (unary)
  from one bit per center (`onesW`).
* `rowsW`: the word list of the rows of the distances (OpenAI's binary rationals); `itemsJ`: the
  distances from a client to the centers; `leastJ`: their least value, a capped fold of `leastOp`
  (`leastJ_pair`); `clientOp`: its square (`clientOp_pair`); `sumW`: the sum over the clients with
  `RationalArray.sumWords` (`sumW_ctx`); `costB`: the comparison with the bound (`costB_ctx`).
-/

namespace KMeansRuntime.Centers
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansLP.FieldMachines (hdB hdB_computes eqB eqB_computes concatWords concatWords_computes
  concatWords_encode explode explode_computes explode_eq maskIndices maskIndices_computes
  maskIndices_eq streamWords streamWords_computes ratHead ratTail dropWords dropWords_computes)

/-! ## Combinators -/

private noncomputable def ap {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) := hf.comp hg

private noncomputable def andB {p q : List Bool → Bool} (hp : PolyComputes (fun x => [p x]))
    (hq : PolyComputes (fun x => [q x])) : PolyComputes (fun x => [p x && q x]) := by
  have h := hp.cond hq (const_computes [false])
  convert h using 1
  funext x
  cases p x <;> rfl

private noncomputable def notB {p : List Bool → Bool} (hp : PolyComputes (fun x => [p x])) :
    PolyComputes (fun x => [!p x]) := by
  have h := hp.cond (const_computes [false]) (const_computes [true])
  convert h using 1
  funext x
  cases p x <;> rfl

private noncomputable def anyB {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => [(f x).any id]) := by
  have h0 := ap BinaryDivision.zeroTest_computes hf
  have h := notB h0
  convert h using 1
  funext x
  congr 1
  cases hb : (f x).any id
  · rw [decide_eq_true ((value_eq_zero_iff (f x)).mpr hb)]
    rfl
  · rw [decide_eq_false (fun hv => Bool.false_ne_true
      (((value_eq_zero_iff (f x)).mp hv).symm.trans hb))]
    rfl

private noncomputable def ratHeadP : PolyComputes ratHead :=
  ((hdB_computes id_computes).append (tail_computes.comp extractPrefix_computes)).pair
    ((tail_computes.comp discardPrefix_computes).comp extractPrefix_computes)

private noncomputable def ratTailP : PolyComputes ratTail :=
  (tail_computes.comp discardPrefix_computes).comp discardPrefix_computes

/-! ## The fields of the input -/

theorem passCtxWord_eq (p : PassCtx) : passCtxWord p = pairBits (p.restr, pairBits (unary p.slots,
    pairBits (p.clients, pairBits (WordList.encode
      (p.dist.map (fun r => (r.map KMeansLP.QueryInput.ratWord).flatten)),
        KMeansLP.QueryInput.ratWord p.bound)))) := by
  rw [passCtxWord, wordsW_eq]
  rfl

def pCtx (x : List Bool) : List Bool := extractPrefix x
/-- The centers mask. -/
def pCm (x : List Bool) : List Bool := discardPrefix x
/-- The mask of the restriction. -/
def pRestr (x : List Bool) : List Bool := extractPrefix (pCtx x)
def pR1 (x : List Bool) : List Bool := discardPrefix (pCtx x)
/-- The number of slots in unary. -/
def pSlots (x : List Bool) : List Bool := extractPrefix (pR1 x)
def pR2 (x : List Bool) : List Bool := discardPrefix (pR1 x)
/-- The client mask. -/
def pCl (x : List Bool) : List Bool := extractPrefix (pR2 x)
def pR3 (x : List Bool) : List Bool := discardPrefix (pR2 x)
/-- The word list of the rows of the distances. -/
def pDist (x : List Bool) : List Bool := extractPrefix (pR3 x)
/-- The bound. -/
def pBound (x : List Bool) : List Bool := discardPrefix (pR3 x)

noncomputable def pCtx_computes : PolyComputes pCtx := extractPrefix_computes
noncomputable def pCm_computes : PolyComputes pCm := discardPrefix_computes
noncomputable def pRestr_computes : PolyComputes pRestr := by
  have h := ap extractPrefix_computes pCtx_computes
  exact h
noncomputable def pR1_computes : PolyComputes pR1 := by
  have h := ap discardPrefix_computes pCtx_computes
  exact h
noncomputable def pSlots_computes : PolyComputes pSlots := by
  have h := ap extractPrefix_computes pR1_computes
  exact h
noncomputable def pR2_computes : PolyComputes pR2 := by
  have h := ap discardPrefix_computes pR1_computes
  exact h
noncomputable def pCl_computes : PolyComputes pCl := by
  have h := ap extractPrefix_computes pR2_computes
  exact h
noncomputable def pR3_computes : PolyComputes pR3 := by
  have h := ap discardPrefix_computes pR2_computes
  exact h
noncomputable def pDist_computes : PolyComputes pDist := by
  have h := ap extractPrefix_computes pR3_computes
  exact h
noncomputable def pBound_computes : PolyComputes pBound := by
  have h := ap discardPrefix_computes pR3_computes
  exact h

section Fields
variable (p : PassCtx) (cm : List Bool)

theorem pCm_ctx : pCm (pairBits (passCtxWord p, cm)) = cm := by
  simp only [pCm, discardPrefix_pairBits]
theorem pRestr_ctx : pRestr (pairBits (passCtxWord p, cm)) = p.restr := by
  simp only [pRestr, pCtx, passCtxWord_eq, extractPrefix_pairBits]
theorem pSlots_ctx : pSlots (pairBits (passCtxWord p, cm)) = unary p.slots := by
  simp only [pSlots, pR1, pCtx, passCtxWord_eq, extractPrefix_pairBits, discardPrefix_pairBits]
theorem pCl_ctx : pCl (pairBits (passCtxWord p, cm)) = p.clients := by
  simp only [pCl, pR2, pR1, pCtx, passCtxWord_eq, extractPrefix_pairBits, discardPrefix_pairBits]
theorem pDist_ctx : pDist (pairBits (passCtxWord p, cm)) =
    WordList.encode (p.dist.map (fun r => (r.map KMeansLP.QueryInput.ratWord).flatten)) := by
  simp only [pDist, pR3, pR2, pR1, pCtx, passCtxWord_eq, extractPrefix_pairBits,
    discardPrefix_pairBits]
theorem pBound_ctx : pBound (pairBits (passCtxWord p, cm)) = KMeansLP.QueryInput.ratWord p.bound := by
  simp only [pBound, pR3, pR2, pR1, pCtx, passCtxWord_eq, extractPrefix_pairBits,
    discardPrefix_pairBits]

end Fields

/-! ## Eligibility -/

/-- Some bit of the centers mask is set. -/
def someB (x : List Bool) : Bool := (pCm x).any id

noncomputable def someB_computes : PolyComputes (fun x => [someB x]) := by
  have h := anyB pCm_computes
  exact h

theorem someB_ctx (p : PassCtx) (cm : List Bool) :
    someB (pairBits (passCtxWord p, cm)) = someBit cm := by
  rw [someB, pCm_ctx]
  rfl

/-- The negation of the bit after the pair separator. -/
def notOpB (y : List Bool) : Bool := !hdB (discardPrefix y)

noncomputable def notOpB_computes : PolyComputes (fun y => [notOpB y]) := by
  have h0 := hdB_computes discardPrefix_computes
  have h := notB h0
  exact h

/-- The bitwise negation of a word. -/
noncomputable def notMapW (g : List Bool) : List Bool :=
  concatWords (WordList.mapWith (fun y => [notOpB y]) (pairBits ([], explode g)))

noncomputable def notMapW_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => notMapW (f x)) := by
  have h := concatWords_computes (ap (WordList.mapWith_computes notOpB_computes)
    ((const_computes []).pair (explode_computes hf)))
  exact h

theorem notMapW_eq (g : List Bool) : notMapW g = g.map not := by
  rw [notMapW, explode_eq, concat_bits, List.map_map]
  apply List.map_congr_left
  intro b _
  simp [notOpB, hdB]

/-- Every set bit of the centers mask is set in the mask of the restriction. -/
noncomputable def insideB (x : List Bool) : Bool := !hdB (meetsW (pCm x) (notMapW (pRestr x)))

noncomputable def insideB_computes : PolyComputes (fun x => [insideB x]) := by
  have h0 := hdB_computes (meetsW_computes pCm_computes (notMapW_computes pRestr_computes))
  have h := notB h0
  exact h

theorem insideB_ctx (p : PassCtx) (cm : List Bool) :
    insideB (pairBits (passCtxWord p, cm)) = insideBits cm p.restr := by
  rw [insideB, pCm_ctx, pRestr_ctx, notMapW_eq, meetsW_eq, insideBits]
  rfl

/-- One bit per set bit of a mask. -/
noncomputable def onesW (cm : List Bool) : List Bool :=
  concatWords (WordList.mapWith (fun _ => [true]) (pairBits ([], maskIndices cm)))

noncomputable def onesW_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => onesW (f x)) := by
  have h := concatWords_computes (ap (WordList.mapWith_computes (const_computes [true]))
    ((const_computes []).pair (maskIndices_computes hf)))
  exact h

theorem map_true {α : Type*} (l : List α) : l.map (fun _ => true) = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, List.length_cons, List.replicate_succ]

theorem onesW_eq (cm : List Bool) : onesW cm = List.replicate (members cm).length true := by
  rw [onesW, maskIndices_members, concat_bits, map_true, List.length_map]

/-- At most `k + c` bits of the centers mask are set. -/
noncomputable def fewB (x : List Bool) : Bool :=
  decide (dropWords (pairBits (pSlots x, onesW (pCm x))) = [])

noncomputable def fewB_computes : PolyComputes (fun x => [fewB x]) := by
  have h := ap isEmpty_computes (dropWords_computes pSlots_computes (onesW_computes pCm_computes))
  exact h

theorem fewB_ctx (p : PassCtx) (cm : List Bool) :
    fewB (pairBits (passCtxWord p, cm)) = fewBits p.slots cm := by
  rw [fewB, pSlots_ctx, pCm_ctx, onesW_eq, fewBits]
  simp [dropWords, unary]
  exact Nat.sub_eq_zero_iff_le

/-- Eligibility. -/
noncomputable def eligB (x : List Bool) : Bool := someB x && insideB x && fewB x

noncomputable def eligB_computes : PolyComputes (fun x => [eligB x]) := by
  have h := andB (andB someB_computes insideB_computes) fewB_computes
  exact h

theorem eligB_ctx (p : PassCtx) (cm : List Bool) :
    eligB (pairBits (passCtxWord p, cm)) = eligibleWord p.restr p.slots cm := by
  rw [eligB, someB_ctx, insideB_ctx, fewB_ctx, eligibleWord]

/-! ## The rows of the distances -/

/-- The word list of the rows of the distances, each a word list of OpenAI's binary rationals. -/
def rowsEnc (dist : List (List ℚ)) : List Bool :=
  WordList.encode (dist.map (fun r => WordList.encode (r.map BinaryRational.encode)))

/-- A row of distances, from the concatenation of its words. -/
noncomputable def rowOp (y : List Bool) : List Bool := streamWords ratHead ratTail (discardPrefix y)

noncomputable def rowOp_computes : PolyComputes rowOp := by
  have h := streamWords_computes ratHeadP ratTailP discardPrefix_computes
  exact h

/-- The rows of the distances. -/
noncomputable def rowsW (x : List Bool) : List Bool := WordList.mapWith rowOp (pairBits ([], pDist x))

noncomputable def rowsW_computes : PolyComputes rowsW := by
  have h := ap (WordList.mapWith_computes rowOp_computes) ((const_computes []).pair pDist_computes)
  exact h

theorem rowsW_ctx (p : PassCtx) (cm : List Bool) :
    rowsW (pairBits (passCtxWord p, cm)) = rowsEnc p.dist := by
  rw [rowsW, pDist_ctx, WordList.mapWith_encode, List.map_map, rowsEnc]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, rowOp, discardPrefix_pairBits]
  exact Ticket.streamWords_ratWords r

theorem lookup_rowsEnc (dist : List (List ℚ)) (j : ℕ) :
    WordList.Lookup.run (pairBits (j.bits, rowsEnc dist)) =
      WordList.encode ((dist.getD j []).map BinaryRational.encode) := by
  rw [rowsEnc, WordList.Lookup.run_encode, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases dist[j]? with
  | none => rfl
  | some r => rfl

/-! ## The least distance from a client to the centers -/

/-- The distance at an index of a row, on `pairBits (row words, index)`. -/
noncomputable def itemOp (z : List Bool) : List Bool :=
  BinaryRational.encode (BinaryRational.decode
    (WordList.Lookup.run (pairBits (discardPrefix z, extractPrefix z))))

noncomputable def itemOp_computes : PolyComputes itemOp := by
  have h := RatOps.ofWords (ap WordList.Lookup.run_computes
    (discardPrefix_computes.pair extractPrefix_computes))
  exact h

theorem itemOp_pair (row : List ℚ) (i : ℕ) :
    itemOp (pairBits (WordList.encode (row.map BinaryRational.encode), i.bits)) =
      BinaryRational.encode (row.getD i 0) := by
  rw [itemOp, extractPrefix_pairBits, discardPrefix_pairBits, decode_lookup]

def cRows (y : List Bool) : List Bool := extractPrefix (extractPrefix y)
def cCm (y : List Bool) : List Bool := discardPrefix (extractPrefix y)

/-- The row of a client, on `pairBits (pairBits (rows, cm), client)`. -/
noncomputable def rowJ (y : List Bool) : List Bool :=
  WordList.Lookup.run (pairBits (discardPrefix y, cRows y))

/-- The distances from a client to the centers. -/
noncomputable def itemsJ (y : List Bool) : List Bool :=
  WordList.mapWith itemOp (pairBits (rowJ y, maskIndices (cCm y)))

noncomputable def itemsJ_computes : PolyComputes itemsJ := by
  have hr : PolyComputes cRows := by
    have h := ap extractPrefix_computes extractPrefix_computes
    exact h
  have hc : PolyComputes cCm := by
    have h := ap discardPrefix_computes extractPrefix_computes
    exact h
  have hrow := ap WordList.Lookup.run_computes (discardPrefix_computes.pair hr)
  have h := ap (WordList.mapWith_computes itemOp_computes) (hrow.pair (maskIndices_computes hc))
  exact h

theorem itemsJ_pair (dist : List (List ℚ)) (cm : List Bool) (j : ℕ) :
    itemsJ (pairBits (pairBits (rowsEnc dist, cm), j.bits)) = WordList.encode
      (((members cm).map (fun i => (dist.getD j []).getD i 0)).map BinaryRational.encode) := by
  simp only [itemsJ, rowJ, cRows, cCm, extractPrefix_pairBits, discardPrefix_pairBits]
  rw [lookup_rowsEnc, maskIndices_members, WordList.mapWith_encode, List.map_map, List.map_map]
  exact congrArg WordList.encode
    (List.map_congr_left (fun i _ => itemOp_pair (dist.getD j []) i))

/-- An optional rational: `none` as the empty word, `some a` as `true :: encode a`. -/
noncomputable def encQ : Option ℚ → List Bool
  | none => []
  | some a => true :: BinaryRational.encode a

def lA (z : List Bool) : List Bool := extractPrefix (discardPrefix z)
def lAcc (z : List Bool) : List Bool := discardPrefix (discardPrefix z)

/-- One step of the least value, on `pairBits (ctx, pairBits (item, accumulator))`. -/
noncomputable def leastOp (z : List Bool) : List Bool :=
  if decide (lAcc z = []) then true :: lA z
  else if decide (BinaryRational.decode (lAcc z).tail ≤ BinaryRational.decode (lA z)) then lAcc z
  else true :: lA z

noncomputable def leastOp_computes : PolyComputes leastOp := by
  have hA : PolyComputes lA := by
    have h := ap extractPrefix_computes discardPrefix_computes
    exact h
  have hAcc : PolyComputes lAcc := by
    have h := ap discardPrefix_computes discardPrefix_computes
    exact h
  have hle := RatOps.le (RatOps.ofWords (ap tail_computes hAcc)) (RatOps.ofWords hA)
  have h := (ap isEmpty_computes hAcc).cond (ap (prefix_computes true) hA)
    (hle.cond hAcc (ap (prefix_computes true) hA))
  exact h

theorem leastOp_pair (acc : Option ℚ) (q : ℚ) :
    leastOp (pairBits ([], pairBits (BinaryRational.encode q, encQ acc))) =
      encQ (leastStep acc q) := by
  cases acc with
  | none => simp [leastOp, lAcc, lA, encQ, leastStep]
  | some b =>
    have h1 : lAcc (pairBits ([], pairBits (BinaryRational.encode q,
        true :: BinaryRational.encode b))) = true :: BinaryRational.encode b := by
      simp only [lAcc, discardPrefix_pairBits]
    have h2 : lA (pairBits ([], pairBits (BinaryRational.encode q,
        true :: BinaryRational.encode b))) = BinaryRational.encode q := by
      simp only [lA, extractPrefix_pairBits, discardPrefix_pairBits]
    simp only [encQ]
    unfold leastOp
    rw [h1, h2, List.tail_cons, BinaryRational.decode_encode, BinaryRational.decode_encode]
    by_cases hbq : b ≤ q <;> simp [hbq, leastStep]

theorem leastStep_fold_mem : ∀ (qs : List ℚ) (acc : Option ℚ) (a : ℚ),
    qs.foldl leastStep acc = some a → acc = some a ∨ a ∈ qs
  | [], _, _, h => Or.inl h
  | q :: qs, acc, a, h => by
    rw [List.foldl_cons] at h
    rcases leastStep_fold_mem qs _ a h with h1 | h1
    · cases acc with
      | none =>
        have e : leastStep none q = some q := rfl
        rw [e, Option.some.injEq] at h1
        exact Or.inr (List.mem_cons.mpr (Or.inl h1.symm))
      | some b =>
        simp only [leastStep] at h1
        split_ifs at h1 with hbq
        · exact Or.inl h1
        · rw [Option.some.injEq] at h1
          exact Or.inr (List.mem_cons.mpr (Or.inl h1.symm))
    · exact Or.inr (List.mem_cons_of_mem q h1)

/-- The least distance from a client to the centers. -/
noncomputable def leastJ (y : List Bool) : List Bool :=
  WordList.CappedFold.run leastOp (pairBits (true :: itemsJ y,
    WordList.Fold.pack (itemsJ y) [] []))

noncomputable def leastJ_computes : PolyComputes leastJ := by
  have hp := WordList.Fold.pack_computes itemsJ_computes (const_computes []) (const_computes [])
  have h := ap (WordList.CappedFold.run_computes leastOp_computes)
    ((ap (prefix_computes true) itemsJ_computes).pair hp)
  exact h

theorem leastJ_pair (dist : List (List ℚ)) (cm : List Bool) (j : ℕ) :
    leastJ (pairBits (pairBits (rowsEnc dist, cm), j.bits)) =
      encQ (leastOf ((members cm).map (fun i => (dist.getD j []).getD i 0))) := by
  have hB : ∀ n, (encQ ((((members cm).map (fun i => (dist.getD j []).getD i 0)).take n).foldl
      leastStep none)).length ≤ (true :: WordList.encode
        (((members cm).map (fun i => (dist.getD j []).getD i 0)).map
          BinaryRational.encode)).length := by
    intro n
    cases hr : (((members cm).map (fun i => (dist.getD j []).getD i 0)).take n).foldl
        leastStep none with
    | none => simp [encQ]
    | some a =>
      rcases leastStep_fold_mem _ none a hr with h | h
      · exact absurd h (by simp)
      · have ha := List.mem_of_mem_take h
        have hl := WordList.length_member_le_encode
          (List.mem_map_of_mem (f := BinaryRational.encode) ha)
        simp only [encQ, List.length_cons]
        omega
  have key := WordList.CappedFold.run_typed encQ BinaryRational.encode leastStep leastOp []
    (true :: WordList.encode (((members cm).map (fun i => (dist.getD j []).getD i 0)).map
      BinaryRational.encode))
    (fun s a => leastOp_pair s a) none ((members cm).map (fun i => (dist.getD j []).getD i 0)) hB
  rw [leastJ, itemsJ_pair]
  exact key

/-- The least distance, zero without centers. -/
noncomputable def valJ (y : List Bool) : List Bool :=
  if decide (leastJ y = []) then BinaryRational.encode 0 else (leastJ y).tail

noncomputable def valJ_computes : PolyComputes valJ := by
  have h := (ap isEmpty_computes leastJ_computes).cond (const_computes (BinaryRational.encode 0))
    (ap tail_computes leastJ_computes)
  exact h

theorem valJ_enc (o : Option ℚ) (y : List Bool) (h : leastJ y = encQ o) :
    valJ y = BinaryRational.encode (o.getD 0) := by
  rw [valJ, h]
  cases o with
  | none => simp [encQ]
  | some a => simp [encQ]

/-- The squared least distance from a client to the centers. -/
noncomputable def clientOp (y : List Bool) : List Bool :=
  BinaryRational.encode (BinaryRational.decode (valJ y) * BinaryRational.decode (valJ y))

noncomputable def clientOp_computes : PolyComputes clientOp := by
  have hv := RatOps.ofWords valJ_computes
  have h := RatOps.mul hv hv
  exact h

theorem clientOp_pair (dist : List (List ℚ)) (cm : List Bool) (j : ℕ) :
    clientOp (pairBits (pairBits (rowsEnc dist, cm), j.bits)) =
      BinaryRational.encode (clientCostOf dist cm j) := by
  rw [clientOp, valJ_enc _ _ (leastJ_pair dist cm j), BinaryRational.decode_encode, clientCostOf,
    sq]

/-! ## The cost test -/

/-- The cost of the centers. -/
noncomputable def sumW (x : List Bool) : List Bool :=
  RationalArray.sumWords (WordList.mapWith clientOp
    (pairBits (pairBits (rowsW x, pCm x), maskIndices (pCl x))))

noncomputable def sumW_computes : PolyComputes sumW := by
  have hm := ap (WordList.mapWith_computes clientOp_computes)
    ((rowsW_computes.pair pCm_computes).pair (maskIndices_computes pCl_computes))
  have h := ap RationalArray.sumWords_computes hm
  exact h

theorem sumW_ctx (p : PassCtx) (cm : List Bool) :
    sumW (pairBits (passCtxWord p, cm)) = BinaryRational.encode (costOf p.dist p.clients cm) := by
  have hs := RationalArray.sumWords_encode ((members p.clients).map (clientCostOf p.dist cm))
  rw [RationalArray.encode, List.map_map] at hs
  rw [sumW, rowsW_ctx, pCm_ctx, pCl_ctx, maskIndices_members, WordList.mapWith_encode, List.map_map,
    costOf, ← hs]
  congr 2
  apply List.map_congr_left
  intro j _
  exact clientOp_pair p.dist cm j

/-- The bound, as OpenAI's binary rational. -/
noncomputable def boundEncW (x : List Bool) : List Bool :=
  WordList.head (streamWords ratHead ratTail (pBound x))

noncomputable def boundEncW_computes : PolyComputes boundEncW := by
  have h := ap WordList.head_computes (streamWords_computes ratHeadP ratTailP pBound_computes)
  exact h

theorem boundEncW_ctx (p : PassCtx) (cm : List Bool) :
    boundEncW (pairBits (passCtxWord p, cm)) = BinaryRational.encode p.bound := by
  have h := Ticket.streamWords_ratWords [p.bound]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at h
  rw [boundEncW, pBound_ctx, h, WordList.encode, WordList.head_cons]

/-- The cost test. -/
noncomputable def costB (x : List Bool) : Bool :=
  decide (BinaryRational.decode (sumW x) ≤ BinaryRational.decode (boundEncW x))

noncomputable def costB_computes : PolyComputes (fun x => [costB x]) := by
  have h := RatOps.le (RatOps.ofWords sumW_computes) (RatOps.ofWords boundEncW_computes)
  exact h

theorem costB_ctx (p : PassCtx) (cm : List Bool) :
    costB (pairBits (passCtxWord p, cm)) = decide (costOf p.dist p.clients cm ≤ p.bound) := by
  rw [costB, sumW_ctx, boundEncW_ctx, BinaryRational.decode_encode, BinaryRational.decode_encode]

/-! ## The pass test -/

/-- **The pass machine** on `pairBits (passCtxWord p, cm)`. -/
noncomputable def passB (x : List Bool) : Bool := eligB x && costB x

noncomputable def passB_computes : PolyComputes (fun x => [passB x]) := by
  have h := andB eligB_computes costB_computes
  exact h

/-- **The pass machine computes the same-source pass test.** -/
theorem passB_ctx (p : PassCtx) (cm : List Bool) :
    passB (pairBits (passCtxWord p, cm)) = passWord p cm := by
  rw [passB, eligB_ctx, costB_ctx, passWord]

/-! ## One context word for the centers and the pass test -/

/-- The context word of the centers and of the pass test. -/
def fullCtxWord (c : Ctx) (p : PassCtx) : List Bool := pairBits (ctxWord c, passCtxWord p)

/-- The centers machine on `pairBits (fullCtxWord c p, w)`. -/
noncomputable def centersFullM (z : List Bool) : List Bool :=
  centersM (pairBits (extractPrefix (extractPrefix z), discardPrefix z))

noncomputable def centersFullM_computes : PolyComputes centersFullM := by
  have h := ap centersM_computes
    ((ap extractPrefix_computes extractPrefix_computes).pair discardPrefix_computes)
  exact h

theorem centersFullM_ctx (c : Ctx) (p : PassCtx) (w : List Bool) (hc : c.clients.length = c.n) :
    centersFullM (pairBits (fullCtxWord c p, w)) = centersWord c w := by
  rw [centersFullM, fullCtxWord, extractPrefix_pairBits, extractPrefix_pairBits,
    discardPrefix_pairBits, centersM_ctx c w hc]

/-- **The pass machine on `pairBits (fullCtxWord c p, w)`**: the pass test of the centers. -/
noncomputable def passFullB (z : List Bool) : Bool :=
  passB (pairBits (discardPrefix (extractPrefix z), centersFullM z))

noncomputable def passFullB_computes : PolyComputes (fun z => [passFullB z]) := by
  have hi := (ap discardPrefix_computes extractPrefix_computes).pair centersFullM_computes
  have h := ap passB_computes hi
  exact h

theorem passFullB_ctx (c : Ctx) (p : PassCtx) (w : List Bool) (hc : c.clients.length = c.n) :
    passFullB (pairBits (fullCtxWord c p, w)) = passWord p (centersWord c w) := by
  rw [passFullB, centersFullM_ctx c p w hc, fullCtxWord, extractPrefix_pairBits,
    discardPrefix_pairBits, passB_ctx]

/-- The pass machine on the centers and the pass context, as a polynomial-time Turing machine. -/
noncomputable def passFullB_tm2 := passFullB_computes.toTM2

/-- The centers machine on the full context, as a polynomial-time Turing machine. -/
noncomputable def centersFullM_tm2 := centersFullM_computes.toTM2

#print axioms passCtxWord_eq
#print axioms pCm_ctx
#print axioms pRestr_ctx
#print axioms pSlots_ctx
#print axioms pCl_ctx
#print axioms pDist_ctx
#print axioms pBound_ctx
#print axioms someB_computes
#print axioms someB_ctx
#print axioms notMapW_computes
#print axioms notMapW_eq
#print axioms insideB_computes
#print axioms insideB_ctx
#print axioms onesW_computes
#print axioms map_true
#print axioms onesW_eq
#print axioms fewB_computes
#print axioms fewB_ctx
#print axioms eligB_computes
#print axioms eligB_ctx
#print axioms rowsW_computes
#print axioms rowsW_ctx
#print axioms lookup_rowsEnc
#print axioms itemOp_computes
#print axioms itemOp_pair
#print axioms itemsJ_computes
#print axioms itemsJ_pair
#print axioms leastOp_computes
#print axioms leastOp_pair
#print axioms leastStep_fold_mem
#print axioms leastJ_computes
#print axioms leastJ_pair
#print axioms valJ_computes
#print axioms valJ_enc
#print axioms clientOp_computes
#print axioms clientOp_pair
#print axioms sumW_computes
#print axioms sumW_ctx
#print axioms boundEncW_computes
#print axioms boundEncW_ctx
#print axioms costB_computes
#print axioms costB_ctx
#print axioms passB
#print axioms passB_computes
#print axioms passB_ctx
#print axioms fullCtxWord
#print axioms centersFullM_computes
#print axioms centersFullM_ctx
#print axioms passFullB_computes
#print axioms passFullB_ctx
#print axioms passFullB_tm2
#print axioms centersFullM_tm2

end KMeansRuntime.Centers
