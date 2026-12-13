import ClaudeFieldLib
import ClaudeQueryWord

/-!
# Index words and the entry words of the boxed assignment query

OpenAI's pinned Lean 4.34.1 only. Word-level definitions and their specifications. The machines
are in `ClaudeFieldEntryMachine`.

* Index words. `ptW` writes a site of a restriction as the binary word of its index. `sumW`
  writes a sum type with a leading tag bit, so `rowW`, `colW`, `jrW` and `scW` write the primal
  rows, the primal columns, the joint rows and the slack-form columns as prefix-tagged words.
  All are injective.
* The context word `ctx` packs the scale `Q`, the budget `k`, the dimension `n` and the flattened
  distance list. `CtxOK ctx n d k Q` says the scale, budget and distance lookups are right.
* `Aword`, `rhsKWord`, `objWord`, `jointWord`, `smWord` and `srWord` compute, as binary rationals,
  the coefficients of the assignment LP, its right-hand side, its objective, the joint optimality
  system, and the slack form `supportMatrix`/`supportRhs`, by case analysis on the tags of the
  index words. `entryWord` and `rhsWord` scale by `Q` and keep the numerator, as `scaledEntry`.
* `block1`, `block2` and `block3` tabulate the three row blocks of `queryRows`, and `rowWordsOf`
  concatenates them into `rowsWord (queryRows d C F k Q)` (`rowWordsOf_spec`).
-/

namespace KMeansLP.FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansLP.QueryInput KMeansBoxQuery

/-! ## Index words -/

/-- A sum type, written with a leading tag bit. -/
def sumW {α β : Type*} (ea : α → List Bool) (eb : β → List Bool) : α ⊕ β → List Bool
  | .inl a => false :: ea a
  | .inr b => true :: eb b

def unitW (_ : Unit) : List Bool := []

/-- A site of a restriction: the binary word of its index. -/
def ptW {n : ℕ} {S : Finset (Fin n)} (j : S) : List Bool := (j : Fin n).val.bits

/-- A client-facility pair. -/
def pW {n : ℕ} {C F : Finset (Fin n)} (p : C × F) : List Bool := pairBits (ptW p.1, ptW p.2)

/-- Primal rows: service, link, budget, upper, `x` lower and `y` lower bounds. -/
def rowW {n : ℕ} {C F : Finset (Fin n)} : Row C F → List Bool :=
  sumW ptW (sumW pW (sumW unitW (sumW ptW (sumW pW ptW))))

/-- Primal columns: assignment variables, then opening variables. -/
def colW {n : ℕ} {C F : Finset (Fin n)} : Col C F → List Bool := sumW pW ptW

/-- Joint rows: primal rows, both halves of dual feasibility, dual nonnegativity, the gap row. -/
def jrW {n : ℕ} {C F : Finset (Fin n)} : JointRow C F → List Bool :=
  sumW rowW (sumW colW (sumW colW (sumW rowW unitW)))

/-- Columns of the slack form: primal variables, dual variables, slacks. -/
def scW {n : ℕ} {C F : Finset (Fin n)} : SlackCol C F → List Bool :=
  sumW (sumW colW rowW) jrW

theorem sumW_injective {α β : Type*} {ea : α → List Bool} {eb : β → List Bool}
    (ha : Function.Injective ea) (hb : Function.Injective eb) : Function.Injective (sumW ea eb) := by
  rintro (a | b) (a' | b') h
  · exact congrArg Sum.inl (ha (List.cons.inj h).2)
  · exact absurd (List.cons.inj h).1 Bool.false_ne_true
  · exact absurd (List.cons.inj h).1 (fun e => Bool.false_ne_true e.symm)
  · exact congrArg Sum.inr (hb (List.cons.inj h).2)

/-- Binary words of naturals are equal exactly when the naturals are. -/
private theorem bits_eq_iff {a b : ℕ} : a.bits = b.bits ↔ a = b :=
  ⟨fun h => by simpa only [value_bits] using congrArg value h, fun h => h ▸ rfl⟩

theorem ptW_injective {n : ℕ} {S : Finset (Fin n)} : Function.Injective (ptW (S := S)) :=
  fun _ _ h => Subtype.ext (Fin.ext (bits_eq_iff.mp h))

/-- `pairBits` is injective. -/
private theorem pairBits_eq_iff {a b c d : List Bool} :
    pairBits (a, b) = pairBits (c, d) ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 := congrArg extractPrefix h
    have h2 := congrArg discardPrefix h
    simp only [extractPrefix_pairBits, discardPrefix_pairBits] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pW_injective {n : ℕ} {C F : Finset (Fin n)} : Function.Injective (pW (C := C) (F := F)) := by
  intro p q h
  obtain ⟨h1, h2⟩ := pairBits_eq_iff.mp h
  exact Prod.ext (ptW_injective h1) (ptW_injective h2)

private theorem unitW_injective : Function.Injective unitW := fun a b _ => Subsingleton.elim a b

theorem rowW_injective {n : ℕ} {C F : Finset (Fin n)} :
    Function.Injective (rowW (C := C) (F := F)) :=
  sumW_injective ptW_injective (sumW_injective pW_injective (sumW_injective unitW_injective
    (sumW_injective ptW_injective (sumW_injective pW_injective ptW_injective))))

theorem colW_injective {n : ℕ} {C F : Finset (Fin n)} :
    Function.Injective (colW (C := C) (F := F)) :=
  sumW_injective pW_injective ptW_injective

theorem jrW_injective {n : ℕ} {C F : Finset (Fin n)} :
    Function.Injective (jrW (C := C) (F := F)) :=
  sumW_injective rowW_injective (sumW_injective colW_injective
    (sumW_injective colW_injective (sumW_injective rowW_injective unitW_injective)))

theorem scW_injective {n : ℕ} {C F : Finset (Fin n)} :
    Function.Injective (scW (C := C) (F := F)) :=
  sumW_injective (sumW_injective colW_injective rowW_injective) jrW_injective

/-! ## The context word -/

/-- The scale `Q`, as a binary rational. -/
def ctxQ (ctx : List Bool) : List Bool := extractPrefix ctx
/-- The budget `k`, as a binary rational. -/
def ctxK (ctx : List Bool) : List Bool := extractPrefix (discardPrefix ctx)
/-- The dimension `n`, in binary. -/
def ctxN (ctx : List Bool) : List Bool := extractPrefix (discardPrefix (discardPrefix ctx))
/-- The distances, row by row, as a word list of binary rationals. -/
def ctxFlat (ctx : List Bool) : List Bool := discardPrefix (discardPrefix (discardPrefix ctx))

/-- The distance at a pair word: entry `n·j+i` of the flattened distance list. -/
def distW (ctx pw : List Bool) : List Bool :=
  WordList.Lookup.run (pairBits ((value (ctxN ctx) * value (extractPrefix pw) +
    value (discardPrefix pw)).bits, ctxFlat ctx))

/-- The context word carries the scale `Q`, the budget `k` and the distances `d`. -/
structure CtxOK (ctx : List Bool) (n : ℕ) (d : Fin n → Fin n → ℚ) (k Q : ℕ) : Prop where
  scale : ctxQ ctx = BinaryRational.encode (Q : ℚ)
  budget : ctxK ctx = BinaryRational.encode (k : ℚ)
  dist : ∀ j i : Fin n,
    distW ctx (pairBits (j.val.bits, i.val.bits)) = BinaryRational.encode (d j i)

/-! ## Entry words -/

def zW : List Bool := BinaryRational.encode 0
def p1W : List Bool := BinaryRational.encode 1
def m1W : List Bool := BinaryRational.encode (-1)

/-- The square of a binary rational. -/
def sqW (u : List Bool) : List Bool := BinaryRational.mulWords (pairBits (u, u))

/-- The coefficient `A i v` of the assignment LP, at the primal row word `rowW i` and the primal
column word `colW v`. -/
def Aword (iw vw : List Bool) : List Bool :=
  if hdB iw then
    if hdB iw.tail then
      if hdB iw.tail.tail then
        if hdB iw.tail.tail.tail then
          if hdB iw.tail.tail.tail.tail then
            -- `yLower i`
            if hdB vw then (if eqB vw.tail iw.tail.tail.tail.tail.tail then m1W else zW) else zW
          else
            -- `xLower q`
            if hdB vw then zW else (if eqB vw.tail iw.tail.tail.tail.tail.tail then m1W else zW)
        else
          -- `upper i`
          if hdB vw then (if eqB vw.tail iw.tail.tail.tail.tail then p1W else zW) else zW
      else
        -- `budget`
        if hdB vw then p1W else zW
    else
      -- `link q`
      if hdB vw then (if eqB vw.tail (discardPrefix iw.tail.tail) then m1W else zW)
      else (if eqB vw.tail iw.tail.tail then p1W else zW)
  else
    -- `service a`
    if hdB vw then zW else (if eqB (extractPrefix vw.tail) iw.tail then m1W else zW)

/-- The right-hand side `rhs k i` at the primal row word `rowW i`. -/
def rhsKWord (ctx iw : List Bool) : List Bool :=
  if hdB iw then
    if hdB iw.tail then
      if hdB iw.tail.tail then
        (if hdB iw.tail.tail.tail then zW else p1W)
      else ctxK ctx
    else zW
  else m1W

/-- The objective `obj v` at the primal column word `colW v`: minus the squared distance of an
assignment variable, zero on an opening variable. -/
def objWord (ctx vw : List Bool) : List Bool :=
  if hdB vw then zW else BinaryRational.negWords (sqW (distW ctx vw.tail))

/-- The entry of the joint optimality system at the joint row word `rw` and the word `vw` of a
primal or dual variable. -/
def jointWord (ctx rw vw : List Bool) : List Bool :=
  if hdB rw then
    if hdB rw.tail then
      if hdB rw.tail.tail then
        if hdB rw.tail.tail.tail then
          -- the gap row
          if hdB vw then rhsKWord ctx vw.tail else BinaryRational.negWords (objWord ctx vw.tail)
        else
          -- dual nonnegativity
          if hdB vw then (if eqB rw.tail.tail.tail.tail vw.tail then m1W else zW) else zW
      else
        -- second half of dual feasibility
        if hdB vw then BinaryRational.negWords (Aword vw.tail rw.tail.tail.tail) else zW
    else
      -- first half of dual feasibility
      if hdB vw then Aword vw.tail rw.tail.tail else zW
  else
    -- a primal row
    if hdB vw then zW else Aword rw.tail vw.tail

/-- The slack-form coefficient `supportMatrix` at a joint row word and a slack-form column word. -/
def smWord (ctx rw cw : List Bool) : List Bool :=
  if hdB cw then (if eqB rw cw.tail then p1W else zW) else jointWord ctx rw cw.tail

/-- The slack-form right-hand side `supportRhs` at a joint row word. -/
def srWord (ctx rw : List Bool) : List Bool :=
  if hdB rw then
    if hdB rw.tail then
      (if hdB rw.tail.tail then zW else BinaryRational.negWords (objWord ctx rw.tail.tail.tail))
    else objWord ctx rw.tail.tail
  else rhsKWord ctx rw.tail

/-- `intWord (scaledEntry Q u)` from the binary rational `u`: the numerator of `Q·u`. -/
def scaleWord (ctx uw : List Bool) : List Bool :=
  pairBits (extractPrefix (BinaryRational.mulWords (pairBits (ctxQ ctx, uw))), [true])

def entryWord (ctx rw cw : List Bool) : List Bool := scaleWord ctx (smWord ctx rw cw)

def rhsWord (ctx rw : List Bool) : List Bool := scaleWord ctx (srWord ctx rw)

/-! ## Specifications of the entry words -/

theorem Aword_spec {n : ℕ} {C F : Finset (Fin n)} (i : Row C F) (v : Col C F) :
    Aword (rowW i) (colW v) = BinaryRational.encode (A i v) := by
  rcases i with a | ⟨qa, qf⟩ | u | f | ⟨qa, qf⟩ | f <;> rcases v with ⟨pa, pf⟩ | g <;>
    simp only [rowW, colW, sumW, Aword, hdB, List.head?_cons, Option.getD_some, List.tail_cons, pW,
      extractPrefix_pairBits, discardPrefix_pairBits, eqB, ptW_injective.eq_iff, pairBits_eq_iff,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, A, Prod.mk.injEq] <;>
    first | rfl | (split_ifs <;> rfl)

theorem rhsKWord_spec {n : ℕ} {C F : Finset (Fin n)} {ctx : List Bool} {k : ℕ}
    (hk : ctxK ctx = BinaryRational.encode (k : ℚ)) (i : Row C F) :
    rhsKWord ctx (rowW i) = BinaryRational.encode (rhs k i) := by
  rcases i with a | q | u | f | q | f <;>
    simp only [rowW, sumW, rhsKWord, hdB, List.head?_cons, Option.getD_some, List.tail_cons,
      Bool.false_eq_true, ↓reduceIte, rhs, hk] <;> rfl

theorem objWord_spec {n : ℕ} {C F : Finset (Fin n)} {ctx : List Bool} {d : Fin n → Fin n → ℚ}
    {k Q : ℕ} (h : CtxOK ctx n d k Q) (v : Col C F) :
    objWord ctx (colW v) = BinaryRational.encode (obj (fun (j : C) (i : F) => d j.val i.val) v) := by
  rcases v with ⟨j, i⟩ | g
  · simp only [colW, sumW, objWord, hdB, List.head?_cons, Option.getD_some, List.tail_cons,
      Bool.false_eq_true, ↓reduceIte, pW, ptW, h.dist, sqW, BinaryRational.mulWords_pair,
      BinaryRational.negWords_encode, obj, sq]
  · rfl

theorem jointWord_spec {n : ℕ} {C F : Finset (Fin n)} {ctx : List Bool} {d : Fin n → Fin n → ℚ}
    {k Q : ℕ} (h : CtxOK ctx n d k Q) (r : JointRow C F) (v : Col C F ⊕ Row C F) :
    jointWord ctx (jrW r) (sumW colW rowW v) =
      BinaryRational.encode (supportMatrix d C F k r (.inl v)) := by
  rcases r with i | j | j | i | u <;> rcases v with c | w <;>
    simp only [jrW, sumW, jointWord, hdB, List.head?_cons, Option.getD_some, List.tail_cons,
      Bool.false_eq_true, ↓reduceIte, Aword_spec, rhsKWord_spec h.budget, objWord_spec h,
      BinaryRational.negWords_encode, eqB, rowW_injective.eq_iff, decide_eq_true_eq,
      supportMatrix, jointRows] <;>
    first | rfl | (split_ifs <;> rfl)

theorem smWord_spec {n : ℕ} {C F : Finset (Fin n)} {ctx : List Bool} {d : Fin n → Fin n → ℚ}
    {k Q : ℕ} (h : CtxOK ctx n d k Q) (r : JointRow C F) (c : SlackCol C F) :
    smWord ctx (jrW r) (scW c) = BinaryRational.encode (supportMatrix d C F k r c) := by
  rcases c with v | s
  · simp only [scW, sumW, smWord, hdB, List.head?_cons, Option.getD_some, List.tail_cons,
      Bool.false_eq_true, ↓reduceIte]
    exact jointWord_spec h r v
  · simp only [scW, sumW, smWord, hdB, List.head?_cons, Option.getD_some, List.tail_cons,
      ↓reduceIte, eqB, jrW_injective.eq_iff, decide_eq_true_eq, supportMatrix]
    split_ifs <;> rfl

theorem srWord_spec {n : ℕ} {C F : Finset (Fin n)} {ctx : List Bool} {d : Fin n → Fin n → ℚ}
    {k Q : ℕ} (h : CtxOK ctx n d k Q) (r : JointRow C F) :
    srWord ctx (jrW r) = BinaryRational.encode (supportRhs d C F k r) := by
  rcases r with i | j | j | i | u <;>
    simp only [jrW, sumW, srWord, hdB, List.head?_cons, Option.getD_some, List.tail_cons,
      Bool.false_eq_true, ↓reduceIte, rhsKWord_spec h.budget, objWord_spec h,
      BinaryRational.negWords_encode, supportRhs, jointRhs] <;> rfl

theorem scaleWord_spec {ctx : List Bool} {Q : ℕ} (hq : ctxQ ctx = BinaryRational.encode (Q : ℚ))
    (u : ℚ) : scaleWord ctx (BinaryRational.encode u) = intWord (scaledEntry Q u) := by
  rw [scaleWord, hq, BinaryRational.mulWords_pair]
  simp only [BinaryRational.encode, extractPrefix_pairBits, intWord, scaledEntry, Rat.num_intCast,
    Rat.den_intCast, Nat.one_bits]

theorem entryWord_spec {n : ℕ} {C F : Finset (Fin n)} {ctx : List Bool} {d : Fin n → Fin n → ℚ}
    {k Q : ℕ} (h : CtxOK ctx n d k Q) (r : JointRow C F) (c : SlackCol C F) :
    entryWord ctx (jrW r) (scW c) = intWord (scaledEntry Q (supportMatrix d C F k r c)) := by
  rw [entryWord, smWord_spec h, scaleWord_spec h.scale]

theorem rhsWord_spec {n : ℕ} {C F : Finset (Fin n)} {ctx : List Bool} {d : Fin n → Fin n → ℚ}
    {k Q : ℕ} (h : CtxOK ctx n d k Q) (r : JointRow C F) :
    rhsWord ctx (jrW r) = intWord (scaledEntry Q (supportRhs d C F k r)) := by
  rw [rhsWord, srWord_spec h, scaleWord_spec h.scale]

/-! ## The three row blocks -/

/-- One entry, as called by `mapWith` with context `pairBits (ctx, rw)` at the column word. -/
def entryF (x : List Bool) : List Bool :=
  entryWord (extractPrefix (extractPrefix x)) (discardPrefix (extractPrefix x)) (discardPrefix x)

/-- One row word, as called by `mapWith` with context `pairBits (ctx, cols)` at the row word. -/
noncomputable def rowF (x : List Bool) : List Bool :=
  pairBits (WordList.mapWith entryF (pairBits (pairBits (extractPrefix (extractPrefix x),
      discardPrefix x), discardPrefix (extractPrefix x))),
    rhsWord (extractPrefix (extractPrefix x)) (discardPrefix x))

/-- The rows `(intRow r, intRhs r)`, from the context and the encoded column and row lists. -/
noncomputable def block1 (ctx cols rows : List Bool) : List Bool :=
  WordList.mapWith rowF (pairBits (pairBits (ctx, cols), rows))

theorem block1_spec {n : ℕ} {C F : Finset (Fin n)} {ctx : List Bool} {d : Fin n → Fin n → ℚ}
    {k Q : ℕ} (h : CtxOK ctx n d k Q) :
    block1 ctx (WordList.encode ((colList C F).map scW)) (WordList.encode ((rowList C F).map jrW)) =
      WordList.encode ((rowList C F).map
        (fun r => rowWord (intRow d C F k Q r, intRhs d C F k Q r))) := by
  simp only [block1, WordList.mapWith_encode, List.map_map, Function.comp_def, rowF,
    extractPrefix_pairBits, discardPrefix_pairBits, entryF, entryWord_spec h, rhsWord_spec h,
    rowWord, intRow, intRhs]

/-- A negated row word, as called by `mapWith` with empty context. -/
noncomputable def negRowF (x : List Bool) : List Bool :=
  pairBits (WordList.mapWith (fun y => BinaryRational.negWords (discardPrefix y))
      (pairBits ([], extractPrefix (discardPrefix x))),
    BinaryRational.negWords (discardPrefix (discardPrefix x)))

/-- Negates every row of an encoded row list. -/
noncomputable def block2 (b : List Bool) : List Bool := WordList.mapWith negRowF (pairBits ([], b))

theorem block2_spec (rs : List (List ℤ × ℤ)) :
    block2 (WordList.encode (rs.map rowWord)) =
      WordList.encode (rs.map (fun p => rowWord (p.1.map (fun z => -z), -p.2))) := by
  simp only [block2, WordList.mapWith_encode, List.map_map, Function.comp_def, negRowF, rowWord,
    extractPrefix_pairBits, discardPrefix_pairBits, intWord, BinaryRational.negWords_encode,
    Int.cast_neg]

/-- A map over `List.finRange` is a map over `List.range` of a function of the value. -/
private theorem map_finRange_eq {β : Type*} (L : ℕ) (f : Fin L → β) (g : ℕ → β)
    (h : ∀ j : Fin L, f j = g j.val) : (List.finRange L).map f = (List.range L).map g := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left (fun j _ => h j)

/-- An entry of the negated identity, at a pair of binary indices. -/
def unitEntryF (x : List Bool) : List Bool :=
  if eqB (extractPrefix x) (discardPrefix x) then intWord (-1) else intWord 0

/-- A row of the negated identity, as called by `mapWith` with the index list as context. -/
noncomputable def unitRowF (x : List Bool) : List Bool :=
  pairBits (WordList.mapWith unitEntryF (pairBits (discardPrefix x, extractPrefix x)), intWord 0)

/-- The nonnegativity rows, one per word of the column list. -/
noncomputable def block3 (cols : List Bool) : List Bool :=
  WordList.mapWith unitRowF (pairBits (WordList.Indices.run cols, WordList.Indices.run cols))

theorem block3_spec (ws : List (List Bool)) :
    block3 (WordList.encode ws) = WordList.encode ((List.finRange ws.length).map (fun j =>
      rowWord ((List.finRange ws.length).map (fun t => if t = j then (-1 : ℤ) else 0), 0))) := by
  rw [block3, WordList.Indices.run_encode, WordList.mapWith_encode, List.map_map]
  congr 1
  symm
  apply map_finRange_eq
  intro j
  rw [Function.comp_apply, unitRowF, extractPrefix_pairBits, discardPrefix_pairBits,
    WordList.mapWith_encode, List.map_map, rowWord, List.map_map]
  refine congrArg (fun l => pairBits (WordList.encode l, intWord 0))
    (map_finRange_eq _ _ _ (fun t => ?_))
  have key : eqB (j : ℕ).bits (t : ℕ).bits = decide (t = j) := by
    rw [eqB, decide_eq_decide, bits_eq_iff, Fin.val_inj]
    exact eq_comm
  simp only [Function.comp_apply, unitEntryF, extractPrefix_pairBits, discardPrefix_pairBits, key,
    decide_eq_true_eq]
  split_ifs <;> rfl

/-- The row field of the query: the three blocks of `queryRows`. -/
noncomputable def rowWordsOf (ctx cols rows : List Bool) : List Bool :=
  block1 ctx cols rows ++ block2 (block1 ctx cols rows) ++ block3 cols

theorem rowWordsOf_spec {n : ℕ} {C F : Finset (Fin n)} {ctx : List Bool}
    {d : Fin n → Fin n → ℚ} {k Q : ℕ} (h : CtxOK ctx n d k Q) :
    rowWordsOf ctx (WordList.encode ((colList C F).map scW))
      (WordList.encode ((rowList C F).map jrW)) = rowsWord (queryRows d C F k Q) := by
  have e1 : (rowList C F).map (fun r => rowWord (intRow d C F k Q r, intRhs d C F k Q r)) =
      ((rowList C F).map (fun r => (intRow d C F k Q r, intRhs d C F k Q r))).map rowWord := by
    rw [List.map_map]
    rfl
  rw [rowWordsOf, block1_spec h, e1, block2_spec, block3_spec, List.length_map]
  simp only [rowsWord, queryRows, List.map_append, WordList.encode_append, List.map_map,
    Function.comp_def]

end KMeansLP.FieldMachines
