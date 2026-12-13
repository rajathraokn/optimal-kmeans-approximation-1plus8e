import ClaudeCentersSource
import ClaudeSamplerMachine
import ClaudeTicketMachine

/-!
# The machine of the centers mask

OpenAI's pinned Lean 4.34.1 only. `centersM` is a polynomial-time machine (`centersM_computes`,
packaged as a `Turing.TM2ComputableInPolyTime` in `centersM_tm2`) for the same-source centers mask
`centersWord` of `ClaudeCentersSource`: on the input `pairBits (ctxWord c, w)` it writes
`centersWord c w` (`centersM_ctx`, for every context whose client mask has `c.n` bits and every
word `w`). On Lean 4.20.1, `ClaudeCentersBridge.program_centers_stateWord` proves that
`centersWord (ctxOf U I.d)` maps the state word of every state of the program to the mask of its
centers; the client mask of `ctxOf U d` is `mask U.clients`, with `n` bits.

The machine follows the definitions of `ClaudeCentersSource` step by step.
* `nOf`, ..., `siteOf`, `wOf`: the fields of the input (`*_ctx`).
* `wRows`, `sRows`: the `n + 1` rows of the state word and of the initial state word, cut by
  OpenAI's seed chunks (`Sampler.seedRows_pack`); `blocksW`: the `m` blocks of `Δ` bits of a row.
* `fullBitsW`, `labelBitsW`, `meetsW`: the opened labels, the labels with a copy in a row, and the
  meeting test (`fullBitsW_ctx`, `labelBitsW_eq`, `meetsW_eq`).
* `restMaskW`: the candidate clients (`restMaskW_ctx`).
* `cheapW`: the first candidate of least radius, a capped fold over the reversed candidates
  (`cheapW_eq`); `dropW`, `setW`: `dropMeeting` and `setBit` (`dropW_eq`, `setW_eq`).
* `scanOp`, `selW`: one step of the scan and the selected clients, a capped fold of `scanOp` over
  the candidates (`scanOp_pair`, `selW_ctx`).
* `bundleOp`, `labelListW`: the labels of the centers (`bundleOp_pair`, `labelListW_ctx`).
* `sitesW`, `memB`, `centersM`: the points of the labels and the mask (`centersM_ctx`).
-/

namespace KMeansRuntime.Centers
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansLP.FieldMachines (hdB hdB_computes eqB eqB_computes concatWords concatWords_computes
  concatWords_encode explode explode_computes explode_eq maskIndices maskIndices_computes
  maskIndices_eq streamWords streamWords_computes ratHead ratTail)

/-! ## Combinators -/

private noncomputable def ap {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) := hf.comp hg

private noncomputable def andB {p q : List Bool → Bool} (hp : PolyComputes (fun x => [p x]))
    (hq : PolyComputes (fun x => [q x])) : PolyComputes (fun x => [p x && q x]) := by
  have h := hp.cond hq (const_computes [false])
  convert h using 1
  funext x
  cases p x <;> rfl

private noncomputable def orB {p q : List Bool → Bool} (hp : PolyComputes (fun x => [p x]))
    (hq : PolyComputes (fun x => [q x])) : PolyComputes (fun x => [p x || q x]) := by
  have h := hp.cond (const_computes [true]) hq
  convert h using 1
  funext x
  cases p x <;> rfl

private noncomputable def notB {p : List Bool → Bool} (hp : PolyComputes (fun x => [p x])) :
    PolyComputes (fun x => [!p x]) := by
  have h := hp.cond (const_computes [false]) (const_computes [true])
  convert h using 1
  funext x
  cases p x <;> rfl

theorem value_eq_zero_iff : ∀ l : List Bool, value l = 0 ↔ l.any id = false
  | [] => by simp [value]
  | b :: l => by
    have ih := value_eq_zero_iff l
    cases b <;> simp [value, ih]

/-- Whether a word has a set bit, as a one-bit word. -/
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

theorem flatten_singletons {α : Type*} (l : List α) (g : α → Bool) :
    (l.map (fun a => [g a])).flatten = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatten_cons, ih, List.map_cons]; rfl

/-- A bit for each word of a word list. -/
theorem concat_bits (b : List Bool → Bool) (ctx : List Bool) (items : List (List Bool)) :
    concatWords (WordList.mapWith (fun x => [b x]) (pairBits (ctx, WordList.encode items))) =
      items.map (fun a => b (pairBits (ctx, a))) := by
  rw [WordList.mapWith_encode, concatWords_encode]
  exact flatten_singletons items (fun a => b (pairBits (ctx, a)))

theorem encode_append : ∀ a b : List (List Bool),
    WordList.encode (a ++ b) = WordList.encode a ++ WordList.encode b
  | [], _ => rfl
  | w :: a, b => by
    rw [List.cons_append, WordList.encode, WordList.encode, encode_append a b]
    simp [WordList.cons, pairBits]

theorem encode_eq_nil (ws : List (List Bool)) : WordList.encode ws = [] ↔ ws = [] := by
  cases ws with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons w ws => exact ⟨fun h => absurd h (WordList.cons_ne_nil _ _), fun h => absurd h (by simp)⟩

theorem bits_inj (a b : ℕ) : a.bits = b.bits ↔ a = b := by
  constructor
  · intro h
    rw [← value_bits a, ← value_bits b, h]
  · rintro rfl
    rfl

theorem range_map' {k : ℕ} {α : Type*} (g : ℕ → α) :
    (List.range k).map g = List.ofFn (fun i : Fin k => g i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem foldl_const' {α β : Type*} (g : α → α) : ∀ (l : List β) (s : α),
    l.foldl (fun st _ => g st) s = g^[l.length] s
  | [], _ => rfl
  | _ :: l, s => by
    rw [List.foldl_cons, foldl_const' g l (g s), List.length_cons, Function.iterate_succ_apply]

theorem copies_false (n : ℕ) : RepeatedAppend.copies n [false] = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [RepeatedAppend.copies, ih, List.replicate_succ']

theorem maskIndices_members (bs : List Bool) :
    maskIndices bs = WordList.encode ((members bs).map Nat.bits) :=
  maskIndices_eq bs

theorem lt_of_mem_members {bs : List Bool} {i : ℕ} (h : i ∈ members bs) : i < bs.length := by
  unfold members at h
  rw [List.mem_filter, List.mem_range] at h
  exact h.1

/-! ## The fields of the input -/

theorem pairW_eq (x y : List Bool) : pairW x y = pairBits (x, y) := rfl

theorem wordsW_eq : ∀ ws : List (List Bool), wordsW ws = WordList.encode ws
  | [] => rfl
  | w :: ws => by
    rw [wordsW, wordsW_eq ws, pairW_eq]
    rfl

theorem ctxWord_eq (c : Ctx) : ctxWord c = pairBits (unary c.n, pairBits (unary c.m,
    pairBits (unary c.Δ, pairBits (unary (c.m * c.Δ), pairBits (c.clients, pairBits (c.start,
      pairBits ((c.radius.map KMeansLP.QueryInput.ratWord).flatten, pairBits (Nat.bits c.fallback,
        WordList.encode (c.site.map Nat.bits))))))))) := by
  rw [ctxWord, wordsW_eq]
  rfl

def t0 (z : List Bool) : List Bool := extractPrefix z
def t1 (z : List Bool) : List Bool := discardPrefix (t0 z)
def t2 (z : List Bool) : List Bool := discardPrefix (t1 z)
def t3 (z : List Bool) : List Bool := discardPrefix (t2 z)
def t4 (z : List Bool) : List Bool := discardPrefix (t3 z)
def t5 (z : List Bool) : List Bool := discardPrefix (t4 z)
def t6 (z : List Bool) : List Bool := discardPrefix (t5 z)
def t7 (z : List Bool) : List Bool := discardPrefix (t6 z)
/-- `n` in unary. -/
def nOf (z : List Bool) : List Bool := extractPrefix (t0 z)
/-- `m` in unary. -/
def mOf (z : List Bool) : List Bool := extractPrefix (t1 z)
/-- `Δ` in unary. -/
def dOf (z : List Bool) : List Bool := extractPrefix (t2 z)
/-- `m * Δ` in unary. -/
def mdOf (z : List Bool) : List Bool := extractPrefix (t3 z)
/-- The client mask. -/
def clOf (z : List Bool) : List Bool := extractPrefix (t4 z)
/-- The initial state word. -/
def stOf (z : List Bool) : List Bool := extractPrefix (t5 z)
/-- The stream of the radii. -/
def radOf (z : List Bool) : List Bool := extractPrefix (t6 z)
/-- The fallback label in binary. -/
def fbOf (z : List Bool) : List Bool := extractPrefix (t7 z)
/-- The word list of the points of the labels, in binary. -/
def siteOf (z : List Bool) : List Bool := discardPrefix (t7 z)
/-- The state word. -/
def wOf (z : List Bool) : List Bool := discardPrefix z

noncomputable def t0_computes : PolyComputes t0 := extractPrefix_computes
noncomputable def t1_computes : PolyComputes t1 := by
  have h := ap discardPrefix_computes t0_computes
  exact h
noncomputable def t2_computes : PolyComputes t2 := by
  have h := ap discardPrefix_computes t1_computes
  exact h
noncomputable def t3_computes : PolyComputes t3 := by
  have h := ap discardPrefix_computes t2_computes
  exact h
noncomputable def t4_computes : PolyComputes t4 := by
  have h := ap discardPrefix_computes t3_computes
  exact h
noncomputable def t5_computes : PolyComputes t5 := by
  have h := ap discardPrefix_computes t4_computes
  exact h
noncomputable def t6_computes : PolyComputes t6 := by
  have h := ap discardPrefix_computes t5_computes
  exact h
noncomputable def t7_computes : PolyComputes t7 := by
  have h := ap discardPrefix_computes t6_computes
  exact h
noncomputable def nOf_computes : PolyComputes nOf := by
  have h := ap extractPrefix_computes t0_computes
  exact h
noncomputable def mOf_computes : PolyComputes mOf := by
  have h := ap extractPrefix_computes t1_computes
  exact h
noncomputable def dOf_computes : PolyComputes dOf := by
  have h := ap extractPrefix_computes t2_computes
  exact h
noncomputable def mdOf_computes : PolyComputes mdOf := by
  have h := ap extractPrefix_computes t3_computes
  exact h
noncomputable def clOf_computes : PolyComputes clOf := by
  have h := ap extractPrefix_computes t4_computes
  exact h
noncomputable def stOf_computes : PolyComputes stOf := by
  have h := ap extractPrefix_computes t5_computes
  exact h
noncomputable def radOf_computes : PolyComputes radOf := by
  have h := ap extractPrefix_computes t6_computes
  exact h
noncomputable def fbOf_computes : PolyComputes fbOf := by
  have h := ap extractPrefix_computes t7_computes
  exact h
noncomputable def siteOf_computes : PolyComputes siteOf := by
  have h := ap discardPrefix_computes t7_computes
  exact h
noncomputable def wOf_computes : PolyComputes wOf := discardPrefix_computes

section Fields
variable (c : Ctx) (w : List Bool)

theorem nOf_ctx : nOf (pairBits (ctxWord c, w)) = unary c.n := by
  simp only [nOf, t0, ctxWord_eq, extractPrefix_pairBits]
theorem mOf_ctx : mOf (pairBits (ctxWord c, w)) = unary c.m := by
  simp only [mOf, t1, t0, ctxWord_eq, extractPrefix_pairBits, discardPrefix_pairBits]
theorem dOf_ctx : dOf (pairBits (ctxWord c, w)) = unary c.Δ := by
  simp only [dOf, t2, t1, t0, ctxWord_eq, extractPrefix_pairBits, discardPrefix_pairBits]
theorem mdOf_ctx : mdOf (pairBits (ctxWord c, w)) = unary (c.m * c.Δ) := by
  simp only [mdOf, t3, t2, t1, t0, ctxWord_eq, extractPrefix_pairBits, discardPrefix_pairBits]
theorem clOf_ctx : clOf (pairBits (ctxWord c, w)) = c.clients := by
  simp only [clOf, t4, t3, t2, t1, t0, ctxWord_eq, extractPrefix_pairBits, discardPrefix_pairBits]
theorem stOf_ctx : stOf (pairBits (ctxWord c, w)) = c.start := by
  simp only [stOf, t5, t4, t3, t2, t1, t0, ctxWord_eq, extractPrefix_pairBits,
    discardPrefix_pairBits]
theorem radOf_ctx :
    radOf (pairBits (ctxWord c, w)) = (c.radius.map KMeansLP.QueryInput.ratWord).flatten := by
  simp only [radOf, t6, t5, t4, t3, t2, t1, t0, ctxWord_eq, extractPrefix_pairBits,
    discardPrefix_pairBits]
theorem fbOf_ctx : fbOf (pairBits (ctxWord c, w)) = Nat.bits c.fallback := by
  simp only [fbOf, t7, t6, t5, t4, t3, t2, t1, t0, ctxWord_eq, extractPrefix_pairBits,
    discardPrefix_pairBits]
theorem siteOf_ctx : siteOf (pairBits (ctxWord c, w)) = WordList.encode (c.site.map Nat.bits) := by
  simp only [siteOf, t7, t6, t5, t4, t3, t2, t1, t0, ctxWord_eq, extractPrefix_pairBits,
    discardPrefix_pairBits]
theorem wOf_ctx : wOf (pairBits (ctxWord c, w)) = w := by
  simp only [wOf, discardPrefix_pairBits]

end Fields

/-! ## Rows and blocks -/

/-- The word list of two words. -/
def shape2 (a b : List Bool) : List Bool := WordList.cons a (WordList.cons b [])

noncomputable def shape2_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => shape2 (f x) (g x)) := by
  have h := WordList.cons_computes hf (WordList.cons_computes hg (const_computes []))
  exact h

theorem shape2_unary (a b : ℕ) : shape2 (unary a) (unary b) = BinarySeed.shape [a, b] := rfl

/-- The rows `0, ..., n` of a word of `n + 1` rows of `m * Δ` bits. -/
theorem rows_eq (m Δ n : ℕ) (bits : List Bool) :
    Sampler.chunkRows (m * Δ) (n + 1) bits =
      Layout.activeRow m Δ bits :: List.ofFn (fun j : Fin n => Layout.oldRow m Δ j bits) := by
  rw [Sampler.chunkRows, List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext j
  simp only [Layout.oldRow, Fin.val_succ]
  rw [Nat.mul_comm (m * Δ)]

/-- The rows of the state word. -/
noncomputable def wRows (z : List Bool) : List Bool :=
  Sampler.seedRows (pairBits (shape2 (true :: nOf z) (mdOf z), wOf z))

/-- The rows of the initial state word. -/
noncomputable def sRows (z : List Bool) : List Bool :=
  Sampler.seedRows (pairBits (shape2 (true :: nOf z) (mdOf z), stOf z))

/-- The shape `[m, Δ]` of the blocks of a row. -/
def shapeB (z : List Bool) : List Bool := shape2 (mOf z) (dOf z)

/-- The blocks of a row, on the shape `[m, Δ]`. -/
noncomputable def blocksW (sh row : List Bool) : List Bool := Sampler.seedRows (pairBits (sh, row))

noncomputable def wRows_computes : PolyComputes wRows := by
  have hs := shape2_computes (ap (prefix_computes true) nOf_computes) mdOf_computes
  have h := ap Sampler.seedRows_computes (hs.pair wOf_computes)
  exact h

noncomputable def sRows_computes : PolyComputes sRows := by
  have hs := shape2_computes (ap (prefix_computes true) nOf_computes) mdOf_computes
  have h := ap Sampler.seedRows_computes (hs.pair stOf_computes)
  exact h

noncomputable def shapeB_computes : PolyComputes shapeB := by
  have h := shape2_computes mOf_computes dOf_computes
  exact h

noncomputable def blocksW_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => blocksW (f x) (g x)) := by
  have h := ap Sampler.seedRows_computes (hf.pair hg)
  exact h

theorem wRows_ctx (c : Ctx) (w : List Bool) :
    wRows (pairBits (ctxWord c, w)) =
      WordList.encode (actRow c w :: List.ofFn (fun j : Fin c.n => oldRow c w j)) := by
  rw [wRows, nOf_ctx, mdOf_ctx, wOf_ctx]
  rw [show true :: unary c.n = unary (c.n + 1) from rfl, shape2_unary, Sampler.seedRows_pack,
    rows_eq]
  rfl

theorem sRows_ctx (c : Ctx) (w : List Bool) :
    sRows (pairBits (ctxWord c, w)) = WordList.encode
      (Layout.activeRow c.m c.Δ c.start :: List.ofFn (fun j : Fin c.n => origRow c j)) := by
  rw [sRows, nOf_ctx, mdOf_ctx, stOf_ctx]
  rw [show true :: unary c.n = unary (c.n + 1) from rfl, shape2_unary, Sampler.seedRows_pack,
    rows_eq]
  rfl

theorem shapeB_ctx (c : Ctx) (w : List Bool) :
    shapeB (pairBits (ctxWord c, w)) = shape2 (unary c.m) (unary c.Δ) := by
  rw [shapeB, mOf_ctx, dOf_ctx]

theorem blocksW_eq (c : Ctx) (row : List Bool) :
    blocksW (shape2 (unary c.m) (unary c.Δ)) row = WordList.encode (blocks c row) := by
  rw [blocksW, shape2_unary, Sampler.seedRows_pack]
  rfl

theorem head_wRows (c : Ctx) (w : List Bool) :
    WordList.head (wRows (pairBits (ctxWord c, w))) = actRow c w := by
  rw [wRows_ctx, WordList.encode, WordList.head_cons]

theorem tail_sRows (c : Ctx) (w : List Bool) :
    WordList.tail (sRows (pairBits (ctxWord c, w))) =
      WordList.encode (List.ofFn (fun j : Fin c.n => origRow c j)) := by
  rw [sRows_ctx, WordList.encode, WordList.tail_cons]

theorem tail_wRows (c : Ctx) (w : List Bool) :
    WordList.tail (wRows (pairBits (ctxWord c, w))) =
      WordList.encode (List.ofFn (fun j : Fin c.n => oldRow c w j)) := by
  rw [wRows_ctx, WordList.encode, WordList.tail_cons]

theorem lookup_rows (rows : ℕ → List Bool) (k i : ℕ) (hi : i < k) :
    WordList.Lookup.run (pairBits (i.bits, WordList.encode (List.ofFn (fun j : Fin k => rows j)))) =
      rows i := by
  rw [WordList.Lookup.run_encode, List.getElem?_ofFn]
  simp [hi]

/-! ## Opened labels, labels with a copy, and the meeting test -/

/-- `openBit` on `pairBits (unary Δ, b)`. -/
def openB (x : List Bool) : Bool := !decide (extractPrefix x = []) && eqB (discardPrefix x) (extractPrefix x)

noncomputable def openB_computes : PolyComputes (fun x => [openB x]) := by
  have h0 := ap isEmpty_computes extractPrefix_computes
  have h := andB (notB h0) (eqB_computes discardPrefix_computes extractPrefix_computes)
  exact h

theorem openB_pair (Δ : ℕ) (b : List Bool) : openB (pairBits (unary Δ, b)) = openBit Δ b := by
  simp only [openB, extractPrefix_pairBits, discardPrefix_pairBits, openBit, eqB, unary]
  cases Δ <;> simp

/-- The opened labels. -/
noncomputable def fullBitsW (z : List Bool) : List Bool :=
  concatWords (WordList.mapWith (fun x => [openB x])
    (pairBits (dOf z, blocksW (shapeB z) (WordList.head (wRows z)))))

noncomputable def fullBitsW_computes : PolyComputes fullBitsW := by
  have hb := blocksW_computes shapeB_computes (ap WordList.head_computes wRows_computes)
  have h := concatWords_computes (ap (WordList.mapWith_computes openB_computes)
    (dOf_computes.pair hb))
  exact h

theorem fullBitsW_ctx (c : Ctx) (w : List Bool) :
    fullBitsW (pairBits (ctxWord c, w)) = fullBits c w := by
  rw [fullBitsW, dOf_ctx, shapeB_ctx, head_wRows, blocksW_eq, concat_bits]
  exact List.map_congr_left (fun b _ => openB_pair c.Δ b)

/-- Whether the word after the pair separator has a set bit. -/
def anyOpB (x : List Bool) : Bool := (discardPrefix x).any id

noncomputable def anyOpB_computes : PolyComputes (fun x => [anyOpB x]) := by
  have h := anyB discardPrefix_computes
  exact h

/-- The labels with a copy in a row, on the shape `[m, Δ]`. -/
noncomputable def labelBitsW (sh row : List Bool) : List Bool :=
  concatWords (WordList.mapWith (fun x => [anyOpB x]) (pairBits ([], blocksW sh row)))

noncomputable def labelBitsW_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => labelBitsW (f x) (g x)) := by
  have h := concatWords_computes (ap (WordList.mapWith_computes anyOpB_computes)
    ((const_computes []).pair (blocksW_computes hf hg)))
  exact h

theorem labelBitsW_eq (c : Ctx) (row : List Bool) :
    labelBitsW (shape2 (unary c.m) (unary c.Δ)) row = labelBits c row := by
  rw [labelBitsW, blocksW_eq, concat_bits]
  exact List.map_congr_left (fun b _ => by simp only [anyOpB, discardPrefix_pairBits])

/-- The bitwise and of a zipped pair. -/
def andOpB (x : List Bool) : Bool :=
  hdB (extractPrefix (discardPrefix x)) && hdB (discardPrefix (discardPrefix x))

noncomputable def andOpB_computes : PolyComputes (fun x => [andOpB x]) := by
  have h := andB (hdB_computes (ap extractPrefix_computes discardPrefix_computes))
    (hdB_computes (ap discardPrefix_computes discardPrefix_computes))
  exact h

/-- The meeting test of two bit lists, as a one-bit word. -/
noncomputable def meetsW (r s : List Bool) : List Bool :=
  [(concatWords (WordList.mapWith (fun x => [andOpB x])
    (pairBits ([], WordList.Zip.run (pairBits (explode r, explode s)))))).any id]

noncomputable def meetsW_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => meetsW (f x) (g x)) := by
  have hz := ap WordList.Zip.run_computes ((explode_computes hf).pair (explode_computes hg))
  have h := anyB (concatWords_computes (ap (WordList.mapWith_computes andOpB_computes)
    ((const_computes []).pair hz)))
  exact h

theorem zipWith_and : ∀ r s : List Bool,
    List.zipWith (fun a b => a && b) r s = (r.zip s).map (fun p => p.1 && p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: r, b :: s => by
    rw [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, zipWith_and r s]

theorem meetsW_eq (r s : List Bool) : meetsW r s = [meets r s] := by
  rw [meetsW, explode_eq, explode_eq, WordList.Zip.run_encode, List.zip_map, List.map_map,
    concat_bits, List.map_map, meets, zipWith_and]
  congr 2

/-! ## The candidate clients -/

/-- The candidate bit of a client, on
`pairBits (pairBits (shape, opened), pairBits ([client], pairBits (old row, original row)))`. -/
noncomputable def restB (x : List Bool) : Bool :=
  (hdB (extractPrefix (discardPrefix x)) &&
      eqB (extractPrefix (discardPrefix (discardPrefix x)))
        (discardPrefix (discardPrefix (discardPrefix x)))) &&
    !hdB (meetsW (labelBitsW (extractPrefix (extractPrefix x))
      (discardPrefix (discardPrefix (discardPrefix x)))) (discardPrefix (extractPrefix x)))

noncomputable def restB_computes : PolyComputes (fun x => [restB x]) := by
  have hcl := hdB_computes (ap extractPrefix_computes discardPrefix_computes)
  have hold := ap extractPrefix_computes (ap discardPrefix_computes discardPrefix_computes)
  have horig := ap discardPrefix_computes (ap discardPrefix_computes discardPrefix_computes)
  have hsh := ap extractPrefix_computes extractPrefix_computes
  have hfull := ap discardPrefix_computes extractPrefix_computes
  have hm := hdB_computes (meetsW_computes (labelBitsW_computes hsh horig) hfull)
  have h := andB (andB hcl (eqB_computes hold horig)) (notB hm)
  exact h

theorem restB_pair (c : Ctx) (full : List Bool) (b : Bool) (o g : List Bool) :
    restB (pairBits (pairBits (shape2 (unary c.m) (unary c.Δ), full), pairBits ([b],
      pairBits (o, g)))) = ((b && decide (o = g)) && !meets (labelBits c g) full) := by
  simp only [restB, extractPrefix_pairBits, discardPrefix_pairBits, labelBitsW_eq, meetsW_eq]
  rfl

/-- The items of the candidate test: client bit, old row and original row of each client. -/
noncomputable def itemsW (z : List Bool) : List Bool :=
  WordList.Zip.run (pairBits (explode (clOf z),
    WordList.Zip.run (pairBits (WordList.tail (wRows z), WordList.tail (sRows z)))))

/-- The candidate clients. -/
noncomputable def restMaskW (z : List Bool) : List Bool :=
  concatWords (WordList.mapWith (fun x => [restB x])
    (pairBits (pairBits (shapeB z, fullBitsW z), itemsW z)))

noncomputable def restMaskW_computes : PolyComputes restMaskW := by
  have hr := ap WordList.Zip.run_computes ((ap WordList.tail_computes wRows_computes).pair
    (ap WordList.tail_computes sRows_computes))
  have hi := ap WordList.Zip.run_computes ((explode_computes clOf_computes).pair hr)
  have h := concatWords_computes (ap (WordList.mapWith_computes restB_computes)
    ((shapeB_computes.pair fullBitsW_computes).pair hi))
  exact h

theorem restMaskW_ctx (c : Ctx) (w : List Bool) (hc : c.clients.length = c.n) :
    restMaskW (pairBits (ctxWord c, w)) = restMask c w := by
  rw [restMaskW, itemsW, shapeB_ctx, fullBitsW_ctx, clOf_ctx, tail_wRows, tail_sRows,
    WordList.Zip.run_encode, explode_eq, WordList.Zip.run_encode, concat_bits]
  apply List.ext_getElem
  · simp [restMask, hc]
  · intro j h1 h2
    have hj : j < c.n := by simpa [restMask] using h2
    have hj' : j < c.clients.length := hc ▸ hj
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, restMask, List.getElem_range]
    rw [restB_pair, restBit, List.getElem?_eq_getElem hj', Option.getD_some]

/-! ## The cheapest candidate -/

/-- An optional label: `none` as the empty word, `some i` as `true :: i.bits`. -/
def encOpt : Option ℕ → List Bool
  | none => []
  | some i => true :: i.bits

/-- One step of `cheapestOf`, as a left fold over the reversed list. -/
def chStep (price : ℕ → ℚ) (acc : Option ℕ) (a : ℕ) : Option ℕ :=
  match acc with
  | none => some a
  | some b => if price a ≤ price b then some a else some b

theorem cheapestOf_foldr (price : ℕ → ℚ) : ∀ l : List ℕ,
    cheapestOf price l = l.foldr (fun a s => chStep price s a) none
  | [] => rfl
  | a :: l => by
    rw [List.foldr_cons, ← cheapestOf_foldr price l]
    cases h : cheapestOf price l with
    | none => simp only [cheapestOf, chStep, h]
    | some b => simp only [cheapestOf, chStep, h]

theorem cheapestOf_foldl (price : ℕ → ℚ) (l : List ℕ) :
    cheapestOf price l = l.reverse.foldl (fun s a => chStep price s a) none := by
  rw [cheapestOf_foldr, List.foldl_reverse]

theorem chStep_fold_mem (price : ℕ → ℚ) : ∀ (l : List ℕ) (s : Option ℕ) (b : ℕ),
    l.foldl (fun s a => chStep price s a) s = some b → s = some b ∨ b ∈ l
  | [], _, _, h => Or.inl h
  | a :: l, s, b, h => by
    rw [List.foldl_cons] at h
    rcases chStep_fold_mem price l _ b h with h1 | h1
    · cases s with
      | none =>
        simp only [chStep, Option.some.injEq] at h1
        subst h1
        exact Or.inr List.mem_cons_self
      | some b' =>
        simp only [chStep] at h1
        split_ifs at h1 with hle
        · simp only [Option.some.injEq] at h1
          subst h1
          exact Or.inr List.mem_cons_self
        · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem a h1)

theorem cheapestOf_mem (price : ℕ → ℚ) (l : List ℕ) (i : ℕ) (h : cheapestOf price l = some i) :
    i ∈ l := by
  rw [cheapestOf_foldl] at h
  rcases chStep_fold_mem price l.reverse none i h with h1 | h1
  · exact absurd h1 (by simp)
  · exact List.mem_reverse.mp h1

theorem decode_nil : BinaryRational.decode [] = 0 := rfl

theorem decode_lookup (radius : List ℚ) (a : ℕ) :
    BinaryRational.decode (WordList.Lookup.run (pairBits (a.bits,
      WordList.encode (radius.map BinaryRational.encode)))) = radius.getD a 0 := by
  rw [WordList.Lookup.run_encode, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases h : radius[a]? with
  | none => exact decode_nil
  | some q => exact BinaryRational.decode_encode q

/-- The item of a fold step. -/
def chA (x : List Bool) : List Bool := extractPrefix (discardPrefix x)
/-- The accumulator of a fold step. -/
def chAcc (x : List Bool) : List Bool := discardPrefix (discardPrefix x)

/-- The radius of the item is at most the radius of the accumulated label. -/
noncomputable def chLe (x : List Bool) : Bool :=
  decide (BinaryRational.decode (WordList.Lookup.run (pairBits (chA x, extractPrefix x))) ≤
    BinaryRational.decode (WordList.Lookup.run (pairBits ((chAcc x).tail, extractPrefix x))))

/-- One step of the cheapest-candidate fold. -/
noncomputable def chOp (x : List Bool) : List Bool :=
  if decide (chAcc x = []) then true :: chA x else if chLe x then true :: chA x else chAcc x

noncomputable def chA_computes : PolyComputes chA := by
  have h := ap extractPrefix_computes discardPrefix_computes
  exact h

noncomputable def chAcc_computes : PolyComputes chAcc := by
  have h := ap discardPrefix_computes discardPrefix_computes
  exact h

noncomputable def chLe_computes : PolyComputes (fun x => [chLe x]) := by
  have h1 := RatOps.ofWords (ap WordList.Lookup.run_computes (chA_computes.pair extractPrefix_computes))
  have h2 := RatOps.ofWords (ap WordList.Lookup.run_computes
    ((ap tail_computes chAcc_computes).pair extractPrefix_computes))
  have h := RatOps.le h1 h2
  exact h

noncomputable def chOp_computes : PolyComputes chOp := by
  have h := (ap isEmpty_computes chAcc_computes).cond (ap (prefix_computes true) chA_computes)
    (chLe_computes.cond (ap (prefix_computes true) chA_computes) chAcc_computes)
  exact h

theorem chOp_pair (radius : List ℚ) (acc : Option ℕ) (a : ℕ) :
    chOp (pairBits (WordList.encode (radius.map BinaryRational.encode), pairBits (a.bits,
      encOpt acc))) = encOpt (chStep (fun i => radius.getD i 0) acc a) := by
  cases acc with
  | none => simp [chOp, chAcc, chA, encOpt, chStep]
  | some b =>
    have hl : chLe (pairBits (WordList.encode (radius.map BinaryRational.encode),
        pairBits (a.bits, true :: b.bits))) = decide (radius.getD a 0 ≤ radius.getD b 0) := by
      simp only [chLe, chA, chAcc, extractPrefix_pairBits, discardPrefix_pairBits, List.tail_cons,
        decode_lookup]
    simp only [chOp, chAcc, chA, encOpt, extractPrefix_pairBits, discardPrefix_pairBits, hl]
    by_cases hle : radius[a]?.getD 0 ≤ radius[b]?.getD 0 <;> simp [hle, chStep]

/-- The cheapest candidate, on `pairBits (radius words, candidate mask)`. -/
noncomputable def cheapW (x : List Bool) : List Bool :=
  WordList.CappedFold.run chOp (pairBits (true :: WordList.reverse (maskIndices (discardPrefix x)),
    WordList.Fold.pack (WordList.reverse (maskIndices (discardPrefix x))) (extractPrefix x) []))

noncomputable def cheapW_computes : PolyComputes cheapW := by
  have hm := ap WordList.reverse_computes (maskIndices_computes discardPrefix_computes)
  have hcap := ap (prefix_computes true) hm
  have hp := WordList.Fold.pack_computes hm extractPrefix_computes (const_computes [])
  have h := ap (WordList.CappedFold.run_computes chOp_computes) (hcap.pair hp)
  exact h

theorem cheapW_eq (radius : List ℚ) (cand : List Bool) :
    cheapW (pairBits (WordList.encode (radius.map BinaryRational.encode), cand)) =
      encOpt (cheapestOf (fun i => radius.getD i 0) (members cand)) := by
  have hm : WordList.reverse (maskIndices cand) =
      WordList.encode ((members cand).reverse.map Nat.bits) := by
    rw [maskIndices_members, WordList.reverse_encode, List.map_reverse]
  have hB : ∀ k, (encOpt (((members cand).reverse.take k).foldl
      (fun s a => chStep (fun i => radius.getD i 0) s a) none)).length ≤
      (true :: WordList.encode ((members cand).reverse.map Nat.bits)).length := by
    intro k
    cases hr : ((members cand).reverse.take k).foldl
        (fun s a => chStep (fun i => radius.getD i 0) s a) none with
    | none => simp [encOpt]
    | some b =>
      rcases chStep_fold_mem _ _ none b hr with h | h
      · exact absurd h (by simp)
      · have hb : b ∈ (members cand).reverse := List.mem_of_mem_take h
        have hl := WordList.length_member_le_encode (List.mem_map_of_mem (f := Nat.bits) hb)
        simp only [encOpt, List.length_cons]
        omega
  have key := WordList.CappedFold.run_typed encOpt Nat.bits
    (fun s a => chStep (fun i => radius.getD i 0) s a) chOp
    (WordList.encode (radius.map BinaryRational.encode))
    (true :: WordList.encode ((members cand).reverse.map Nat.bits))
    (fun s a => chOp_pair radius s a) none (members cand).reverse hB
  rw [cheapW, extractPrefix_pairBits, discardPrefix_pairBits, hm]
  rw [cheapestOf_foldl]
  exact key

/-! ## Dropping the meeting candidates and selecting a client -/

/-- The candidate bit after a pick, on `pairBits (picked row, pairBits ([candidate], row))`. -/
noncomputable def dropB (y : List Bool) : Bool :=
  hdB (extractPrefix (discardPrefix y)) &&
    !hdB (meetsW (extractPrefix y) (discardPrefix (discardPrefix y)))

noncomputable def dropB_computes : PolyComputes (fun y => [dropB y]) := by
  have h := andB (hdB_computes (ap extractPrefix_computes discardPrefix_computes))
    (notB (hdB_computes (meetsW_computes extractPrefix_computes
      (ap discardPrefix_computes discardPrefix_computes))))
  exact h

/-- `dropMeeting`, from the picked row, the candidate mask and the word list of the rows. -/
noncomputable def dropW (row cand rows : List Bool) : List Bool :=
  concatWords (WordList.mapWith (fun y => [dropB y])
    (pairBits (row, WordList.Zip.run (pairBits (explode cand, rows)))))

noncomputable def dropW_computes {f g h : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) (hh : PolyComputes h) :
    PolyComputes (fun x => dropW (f x) (g x) (h x)) := by
  have hz := ap WordList.Zip.run_computes ((explode_computes hg).pair hh)
  have hm := concatWords_computes (ap (WordList.mapWith_computes dropB_computes) (hf.pair hz))
  exact hm

theorem dropW_eq (c : Ctx) (i : ℕ) (cand : List Bool) (hl : cand.length = c.n) :
    dropW (origRow c i) cand (WordList.encode (List.ofFn (fun j : Fin c.n => origRow c j))) =
      dropMeeting c i cand := by
  rw [dropW, explode_eq, WordList.Zip.run_encode, concat_bits]
  apply List.ext_getElem
  · simp [dropMeeting, hl]
  · intro j h1 h2
    have hj : j < cand.length := by simpa [dropMeeting] using h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, dropMeeting,
      List.getElem_range]
    simp only [dropB, extractPrefix_pairBits, discardPrefix_pairBits, meetsW_eq, hdB,
      List.head?_cons, Option.getD_some, List.getElem?_eq_getElem hj]

/-- The selected bit after a pick, on `pairBits (picked index, pairBits ([selected], index))`. -/
def setB (y : List Bool) : Bool :=
  hdB (extractPrefix (discardPrefix y)) || eqB (discardPrefix (discardPrefix y)) (extractPrefix y)

noncomputable def setB_computes : PolyComputes (fun y => [setB y]) := by
  have h := orB (hdB_computes (ap extractPrefix_computes discardPrefix_computes))
    (eqB_computes (ap discardPrefix_computes discardPrefix_computes) extractPrefix_computes)
  exact h

/-- `setBit`, from the picked index in binary and the selected mask. -/
noncomputable def setW (ib sel : List Bool) : List Bool :=
  concatWords (WordList.mapWith (fun y => [setB y])
    (pairBits (ib, WordList.Zip.run (pairBits (explode sel, WordList.Indices.run (explode sel))))))

noncomputable def setW_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => setW (f x) (g x)) := by
  have he := explode_computes hg
  have hz := ap WordList.Zip.run_computes (he.pair (ap WordList.Indices.run_computes he))
  have hm := concatWords_computes (ap (WordList.mapWith_computes setB_computes) (hf.pair hz))
  exact hm

theorem setW_eq (i : ℕ) (sel : List Bool) : setW i.bits sel = setBit i sel := by
  rw [setW, explode_eq, WordList.Indices.run_encode, WordList.Zip.run_encode, concat_bits]
  apply List.ext_getElem
  · simp [setBit]
  · intro j h1 h2
    have hj : j < sel.length := by simpa [setBit] using h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range, setBit]
    simp only [setB, extractPrefix_pairBits, discardPrefix_pairBits, hdB, eqB, List.head?_cons,
      Option.getD_some, List.getElem?_eq_getElem hj, bits_inj]

/-! ## The scan -/

def sRad (x : List Bool) : List Bool := extractPrefix (extractPrefix x)
def sRws (x : List Bool) : List Bool := discardPrefix (extractPrefix x)
def sAcc (x : List Bool) : List Bool := discardPrefix (discardPrefix x)
def sCand (x : List Bool) : List Bool := extractPrefix (sAcc x)
def sSel (x : List Bool) : List Bool := discardPrefix (sAcc x)
/-- The pick of a scan step. -/
noncomputable def sPick (x : List Bool) : List Bool := cheapW (pairBits (sRad x, sCand x))

/-- One step of the scan, on
`pairBits (pairBits (radius words, original rows), pairBits (item, pairBits (cand, sel)))`. -/
noncomputable def scanOp (x : List Bool) : List Bool :=
  if decide (sPick x = []) then sAcc x else
    pairBits (dropW (WordList.Lookup.run (pairBits ((sPick x).tail, sRws x))) (sCand x) (sRws x),
      setW (sPick x).tail (sSel x))

noncomputable def scanOp_computes : PolyComputes scanOp := by
  have hrad : PolyComputes sRad := by
    have h := ap extractPrefix_computes extractPrefix_computes
    exact h
  have hrws : PolyComputes sRws := by
    have h := ap discardPrefix_computes extractPrefix_computes
    exact h
  have hacc : PolyComputes sAcc := by
    have h := ap discardPrefix_computes discardPrefix_computes
    exact h
  have hcand : PolyComputes sCand := by
    have h := ap extractPrefix_computes hacc
    exact h
  have hsel : PolyComputes sSel := by
    have h := ap discardPrefix_computes hacc
    exact h
  have hpick : PolyComputes sPick := by
    have h := ap cheapW_computes (hrad.pair hcand)
    exact h
  have hpt := ap tail_computes hpick
  have hrow := ap WordList.Lookup.run_computes (hpt.pair hrws)
  have hd := dropW_computes hrow hcand hrws
  have hs := setW_computes hpt hsel
  have h := (ap isEmpty_computes hpick).cond hacc (hd.pair hs)
  exact h

/-- The context of the scan: the radius words and the original rows. -/
def scanCtxOf (c : Ctx) : List Bool :=
  pairBits (WordList.encode (c.radius.map BinaryRational.encode),
    WordList.encode (List.ofFn (fun j : Fin c.n => origRow c j)))

theorem scanOp_pair (c : Ctx) (it cand sel : List Bool) (hl : cand.length = c.n) :
    scanOp (pairBits (scanCtxOf c, pairBits (it, pairBits (cand, sel)))) =
      pairBits ((scanStep c (cand, sel)).1, (scanStep c (cand, sel)).2) := by
  have hpick : sPick (pairBits (scanCtxOf c, pairBits (it, pairBits (cand, sel)))) =
      encOpt (cheapestOf (price c) (members cand)) := by
    simp only [sPick, sRad, sCand, sAcc, scanCtxOf, extractPrefix_pairBits, discardPrefix_pairBits]
    exact cheapW_eq c.radius cand
  unfold scanOp
  rw [hpick]
  unfold scanStep
  cases hch : cheapestOf (price c) (members cand) with
  | none =>
    simp only [encOpt, sAcc, discardPrefix_pairBits, decide_true, ite_true]
  | some i =>
    have hi : i < c.n := hl ▸ lt_of_mem_members (cheapestOf_mem _ _ i hch)
    simp only [encOpt, List.tail_cons, sRws, sCand, sSel, sAcc, scanCtxOf, extractPrefix_pairBits,
      discardPrefix_pairBits]
    rw [lookup_rows (fun j => origRow c j) c.n i hi, dropW_eq c i cand hl, setW_eq]
    simp

theorem scanStep_length (c : Ctx) (st : List Bool × List Bool) :
    (scanStep c st).1.length = st.1.length ∧ (scanStep c st).2.length = st.2.length := by
  unfold scanStep
  cases cheapestOf (price c) (members st.1) with
  | none => exact ⟨rfl, rfl⟩
  | some i => exact ⟨by simp [dropMeeting], by simp [setBit]⟩

theorem scanStep_iter_length (c : Ctx) : ∀ (k : ℕ) (st : List Bool × List Bool),
    ((scanStep c)^[k] st).1.length = st.1.length ∧ ((scanStep c)^[k] st).2.length = st.2.length
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, st => by
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := scanStep_iter_length c k (scanStep c st)
    obtain ⟨h3, h4⟩ := scanStep_length c st
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem scanOp_item (ctx v a : List Bool) :
    scanOp (pairBits (ctx, pairBits (v, a))) = scanOp (pairBits (ctx, pairBits ([], a))) := by
  simp only [scanOp, sPick, sRad, sRws, sAcc, sCand, sSel, extractPrefix_pairBits,
    discardPrefix_pairBits]

theorem fold_scan (ctx : List Bool) : ∀ (ws : List (List Bool)) (a : List Bool),
    ws.foldl (WordList.Fold.operation scanOp ctx) a =
      (fun a => scanOp (pairBits (ctx, pairBits ([], a))))^[ws.length] a
  | [], _ => rfl
  | v :: ws, a => by
    rw [List.foldl_cons, fold_scan ctx ws, List.length_cons, Function.iterate_succ_apply]
    simp only [WordList.Fold.operation]
    rw [scanOp_item]

theorem scan_iter (c : Ctx) : ∀ (k : ℕ) (cand sel : List Bool), cand.length = c.n →
    (fun a => scanOp (pairBits (scanCtxOf c, pairBits ([], a))))^[k] (pairBits (cand, sel)) =
      pairBits (((scanStep c)^[k] (cand, sel)).1, ((scanStep c)^[k] (cand, sel)).2)
  | 0, _, _, _ => rfl
  | k + 1, cand, sel, hl => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [scanOp_pair c [] cand sel hl,
      scan_iter c k _ _ (((scanStep_length c (cand, sel)).1).trans hl)]

/-- The context of the scan read from the input. -/
noncomputable def scanCtxW (z : List Bool) : List Bool :=
  pairBits (streamWords ratHead ratTail (radOf z), WordList.tail (sRows z))

/-- The start of the scan: the candidates and no selected client. -/
noncomputable def acc0 (z : List Bool) : List Bool :=
  pairBits (restMaskW z, RepeatedAppend.copies (nOf z).length [false])

/-- The selected clients. -/
noncomputable def selW (z : List Bool) : List Bool :=
  discardPrefix (WordList.CappedFold.run scanOp (pairBits (acc0 z,
    WordList.Fold.pack (maskIndices (restMaskW z)) (scanCtxW z) (acc0 z))))

private noncomputable def ratHeadM : PolyComputes ratHead :=
  ((hdB_computes id_computes).append (tail_computes.comp extractPrefix_computes)).pair
    ((tail_computes.comp discardPrefix_computes).comp extractPrefix_computes)

private noncomputable def ratTailM : PolyComputes ratTail :=
  (tail_computes.comp discardPrefix_computes).comp discardPrefix_computes

noncomputable def scanCtxW_computes : PolyComputes scanCtxW := by
  have hr := streamWords_computes ratHeadM ratTailM radOf_computes
  have h := hr.pair (ap WordList.tail_computes sRows_computes)
  exact h

noncomputable def acc0_computes : PolyComputes acc0 := by
  have h := restMaskW_computes.pair (UnaryResources.copy_computes nOf_computes
    (const_computes [false]))
  exact h

noncomputable def selW_computes : PolyComputes selW := by
  have hp := WordList.Fold.pack_computes (maskIndices_computes restMaskW_computes)
    scanCtxW_computes acc0_computes
  have h := ap discardPrefix_computes
    (ap (WordList.CappedFold.run_computes scanOp_computes) (acc0_computes.pair hp))
  exact h

theorem scanCtxW_ctx (c : Ctx) (w : List Bool) :
    scanCtxW (pairBits (ctxWord c, w)) = scanCtxOf c := by
  rw [scanCtxW, radOf_ctx, Ticket.streamWords_ratWords, tail_sRows]
  rfl

theorem selW_ctx (c : Ctx) (w : List Bool) (hc : c.clients.length = c.n) :
    selW (pairBits (ctxWord c, w)) = selectedMask c w := by
  have hlen : (restMask c w).length = c.n := by simp [restMask]
  have hcp : RepeatedAppend.copies (nOf (pairBits (ctxWord c, w))).length [false] =
      List.replicate c.n false := by
    rw [nOf_ctx, unary, List.length_replicate, copies_false]
  have hB : ∀ k, ((((members (restMask c w)).map Nat.bits).take k).foldl
      (WordList.Fold.operation scanOp (scanCtxOf c))
      (pairBits (restMask c w, List.replicate c.n false))).length ≤
      (pairBits (restMask c w, List.replicate c.n false)).length := by
    intro k
    rw [fold_scan, scan_iter c _ _ _ hlen, pairBits_length, pairBits_length]
    obtain ⟨h1, h2⟩ := scanStep_iter_length c
      ((((members (restMask c w)).map Nat.bits).take k).length)
      (restMask c w, List.replicate c.n false)
    simp only at h1 h2 ⊢
    omega
  rw [selW, acc0, restMaskW_ctx c w hc, scanCtxW_ctx, hcp, maskIndices_members,
    WordList.CappedFold.run_pack scanOp _ _ _ _ hB, fold_scan, scan_iter c _ _ _ hlen,
    discardPrefix_pairBits, List.length_map, selectedMask, foldl_const']

/-! ## The labels of the centers -/

def bSh (x : List Bool) : List Bool := extractPrefix (extractPrefix x)
def bFb (x : List Bool) : List Bool := extractPrefix (discardPrefix (extractPrefix x))
def bRws (x : List Bool) : List Bool := discardPrefix (discardPrefix (extractPrefix x))
/-- The labels with a copy in the original row of the client, in binary. -/
noncomputable def bMs (x : List Bool) : List Bool :=
  maskIndices (labelBitsW (bSh x) (WordList.Lookup.run (pairBits (discardPrefix x, bRws x))))

/-- The bundle label of a selected client, on
`pairBits (pairBits (shape, pairBits (fallback, original rows)), client)`. -/
noncomputable def bundleOp (x : List Bool) : List Bool :=
  if decide (bMs x = []) then bFb x else WordList.head (bMs x)

noncomputable def bundleOp_computes : PolyComputes bundleOp := by
  have hsh : PolyComputes bSh := by
    have h := ap extractPrefix_computes extractPrefix_computes
    exact h
  have hfb : PolyComputes bFb := by
    have h := ap extractPrefix_computes (ap discardPrefix_computes extractPrefix_computes)
    exact h
  have hrws : PolyComputes bRws := by
    have h := ap discardPrefix_computes (ap discardPrefix_computes extractPrefix_computes)
    exact h
  have hms : PolyComputes bMs := by
    have h := maskIndices_computes (labelBitsW_computes hsh
      (ap WordList.Lookup.run_computes (discardPrefix_computes.pair hrws)))
    exact h
  have h := (ap isEmpty_computes hms).cond hfb (ap WordList.head_computes hms)
  exact h

theorem labelBits_length (c : Ctx) (row : List Bool) : (labelBits c row).length = c.m := by
  simp [labelBits, blocks, Sampler.chunkRows]

theorem bundleLabel_members (c : Ctx) (row : List Bool) :
    bundleLabel c row = ((members (labelBits c row)).head?).getD c.fallback := by
  rw [bundleLabel, members, labelBits_length, List.head?_filter]

theorem bundleOp_pair (c : Ctx) (i : ℕ) (hi : i < c.n) :
    bundleOp (pairBits (pairBits (shape2 (unary c.m) (unary c.Δ), pairBits (c.fallback.bits,
      WordList.encode (List.ofFn (fun j : Fin c.n => origRow c j)))), i.bits)) =
      (bundleLabel c (origRow c i)).bits := by
  have hms : bMs (pairBits (pairBits (shape2 (unary c.m) (unary c.Δ), pairBits (c.fallback.bits,
      WordList.encode (List.ofFn (fun j : Fin c.n => origRow c j)))), i.bits)) =
      WordList.encode ((members (labelBits c (origRow c i))).map Nat.bits) := by
    simp only [bMs, bSh, bRws, extractPrefix_pairBits, discardPrefix_pairBits]
    rw [lookup_rows (fun j => origRow c j) c.n i hi, labelBitsW_eq, maskIndices_members]
  unfold bundleOp
  rw [hms, bundleLabel_members]
  cases members (labelBits c (origRow c i)) with
  | nil => simp [bFb, WordList.encode]
  | cons a l =>
    simp only [List.map_cons, WordList.encode, WordList.head_cons, List.head?_cons,
      Option.getD_some]
    simp [WordList.cons]

/-- The context of the bundle labels read from the input. -/
noncomputable def bundleCtx (z : List Bool) : List Bool :=
  pairBits (shapeB z, pairBits (fbOf z, WordList.tail (sRows z)))

/-- The labels of the base centers. -/
noncomputable def labelsS (z : List Bool) : List Bool :=
  maskIndices (fullBitsW z) ++ WordList.mapWith bundleOp (pairBits (bundleCtx z, maskIndices (selW z)))

/-- The labels of the centers: the base labels, or the fallback label. -/
noncomputable def labelListW (z : List Bool) : List Bool :=
  if decide (labelsS z = []) then WordList.cons (fbOf z) [] else labelsS z

noncomputable def labelListW_computes : PolyComputes labelListW := by
  have hctx := shapeB_computes.pair (fbOf_computes.pair (ap WordList.tail_computes sRows_computes))
  have hS : PolyComputes labelsS := by
    have h := (maskIndices_computes fullBitsW_computes).append
      (ap (WordList.mapWith_computes bundleOp_computes) (hctx.pair (maskIndices_computes selW_computes)))
    exact h
  have h := (ap isEmpty_computes hS).cond (WordList.cons_computes fbOf_computes (const_computes []))
    hS
  exact h

theorem selectedMask_length (c : Ctx) (w : List Bool) : (selectedMask c w).length = c.n := by
  rw [selectedMask, foldl_const']
  rw [(scanStep_iter_length c _ _).2]
  simp

theorem labelsS_ctx (c : Ctx) (w : List Bool) (hc : c.clients.length = c.n) :
    labelsS (pairBits (ctxWord c, w)) = WordList.encode
      ((members (fullBits c w) ++ (members (selectedMask c w)).map
        (fun i => bundleLabel c (origRow c i))).map Nat.bits) := by
  rw [labelsS, fullBitsW_ctx, selW_ctx c w hc, bundleCtx, shapeB_ctx, fbOf_ctx, tail_sRows,
    maskIndices_members, maskIndices_members, WordList.mapWith_encode, List.map_append,
    encode_append, List.map_map, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i hi
  have hi' : i < c.n := selectedMask_length c w ▸ lt_of_mem_members hi
  exact bundleOp_pair c i hi'

theorem labelListW_ctx (c : Ctx) (w : List Bool) (hc : c.clients.length = c.n) :
    labelListW (pairBits (ctxWord c, w)) = WordList.encode ((labelList c w).map Nat.bits) := by
  rw [labelListW, labelsS_ctx c w hc, fbOf_ctx, labelList]
  by_cases hS : (members (fullBits c w) ++ (members (selectedMask c w)).map
      (fun i => bundleLabel c (origRow c i))) = []
  · rw [hS]
    simp [WordList.encode]
  · have h1 : decide (WordList.encode ((members (fullBits c w) ++ (members (selectedMask c w)).map
        (fun i => bundleLabel c (origRow c i))).map Nat.bits) = []) = false := by
      rw [decide_eq_false_iff_not, encode_eq_nil, List.map_eq_nil_iff]
      exact hS
    have h2 : (members (fullBits c w) ++ (members (selectedMask c w)).map
        (fun i => bundleLabel c (origRow c i))).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      exact hS
    rw [h1, h2]
    rfl

/-! ## The mask of the points of the centers -/

/-- The point of a label, on `pairBits (points, label)`. -/
noncomputable def siteOp (y : List Bool) : List Bool :=
  WordList.Lookup.run (pairBits (discardPrefix y, extractPrefix y))

noncomputable def siteOp_computes : PolyComputes siteOp := by
  have h := ap WordList.Lookup.run_computes (discardPrefix_computes.pair extractPrefix_computes)
  exact h

/-- The points of the labels of the centers. -/
noncomputable def sitesW (z : List Bool) : List Bool :=
  WordList.mapWith siteOp (pairBits (siteOf z, labelListW z))

noncomputable def sitesW_computes : PolyComputes sitesW := by
  have h := ap (WordList.mapWith_computes siteOp_computes) (siteOf_computes.pair labelListW_computes)
  exact h

theorem siteOp_pair (site : List ℕ) (f : ℕ) :
    siteOp (pairBits (WordList.encode (site.map Nat.bits), f.bits)) = (site.getD f 0).bits := by
  rw [siteOp, extractPrefix_pairBits, discardPrefix_pairBits, WordList.Lookup.run_encode,
    List.getElem?_map, List.getD_eq_getElem?_getD]
  cases site[f]? with
  | none => rfl
  | some s => rfl

theorem sitesW_ctx (c : Ctx) (w : List Bool) (hc : c.clients.length = c.n) :
    sitesW (pairBits (ctxWord c, w)) =
      WordList.encode (((labelList c w).map (fun f => c.site.getD f 0)).map Nat.bits) := by
  rw [sitesW, siteOf_ctx, labelListW_ctx c w hc, WordList.mapWith_encode, List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro f _
  exact siteOp_pair c.site f

/-- Word equality of the two components. -/
def eqP (u : List Bool) : Bool := eqB (extractPrefix u) (discardPrefix u)

noncomputable def eqP_computes : PolyComputes (fun u => [eqP u]) := by
  have h := eqB_computes extractPrefix_computes discardPrefix_computes
  exact h

/-- Whether a point is the point of a center, on `pairBits (points of the centers, point)`. -/
noncomputable def memB (y : List Bool) : Bool :=
  !decide (WordList.Find.run eqP (pairBits (discardPrefix y, extractPrefix y)) = [])

noncomputable def memB_computes : PolyComputes (fun y => [memB y]) := by
  have h1 := ap (WordList.Find.run_computes eqP_computes)
    (discardPrefix_computes.pair extractPrefix_computes)
  have h0 := ap isEmpty_computes h1
  have h := notB h0
  exact h

theorem memB_pair (sv : List ℕ) (p : ℕ) :
    memB (pairBits (WordList.encode (sv.map Nat.bits), p.bits)) = sv.any (fun s => s == p) := by
  rw [memB, extractPrefix_pairBits, discardPrefix_pairBits, WordList.Find.run_encode]
  by_cases hp : ∃ s ∈ sv, s = p
  · obtain ⟨s, hs, rfl⟩ := hp
    have hany : sv.any (fun s' => s' == s) = true := List.any_eq_true.mpr ⟨s, hs, beq_self_eq_true s⟩
    rw [hany]
    cases hf : (sv.map Nat.bits).find? (fun w => eqP (pairBits (s.bits, w))) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      apply hf s.bits (List.mem_map_of_mem hs)
      simp [eqP, eqB]
    | some v => rfl
  · have hany : sv.any (fun s => s == p) = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨s, hs, he⟩ := List.any_eq_true.mp h
      exact hp ⟨s, hs, beq_iff_eq.mp he⟩
    rw [hany]
    have hf : (sv.map Nat.bits).find? (fun w => eqP (pairBits (p.bits, w))) = none := by
      rw [List.find?_eq_none]
      intro v hv
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
      simp only [eqP, eqB, extractPrefix_pairBits, discardPrefix_pairBits, decide_eq_true_eq,
        bits_inj]
      exact fun h => hp ⟨s, hs, h.symm⟩
    rw [hf]
    rfl

/-- **The centers machine.** On `pairBits (ctxWord c, w)`, the mask of the points of the
centers. -/
noncomputable def centersM (z : List Bool) : List Bool :=
  concatWords (WordList.mapWith (fun y => [memB y])
    (pairBits (sitesW z, WordList.Indices.run (explode (nOf z)))))

noncomputable def centersM_computes : PolyComputes centersM := by
  have hi := ap WordList.Indices.run_computes (explode_computes nOf_computes)
  have h := concatWords_computes (ap (WordList.mapWith_computes memB_computes)
    (sitesW_computes.pair hi))
  exact h

/-- **The centers machine computes the same-source centers mask** on every context whose client
mask has `c.n` bits and every word `w`. -/
theorem centersM_ctx (c : Ctx) (w : List Bool) (hc : c.clients.length = c.n) :
    centersM (pairBits (ctxWord c, w)) = centersWord c w := by
  rw [centersM, sitesW_ctx c w hc, nOf_ctx, explode_eq, WordList.Indices.run_encode, concat_bits,
    unary, List.length_map, List.length_replicate, List.map_map, centersWord]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply]
  rw [memB_pair, List.any_map]
  rfl

/-- The centers machine as a polynomial-time Turing machine with stacks. -/
noncomputable def centersM_tm2 := centersM_computes.toTM2

#print axioms value_eq_zero_iff
#print axioms flatten_singletons
#print axioms concat_bits
#print axioms encode_append
#print axioms encode_eq_nil
#print axioms bits_inj
#print axioms range_map'
#print axioms foldl_const'
#print axioms copies_false
#print axioms maskIndices_members
#print axioms lt_of_mem_members
#print axioms ctxWord_eq
#print axioms nOf_ctx
#print axioms siteOf_ctx
#print axioms wOf_ctx
#print axioms rows_eq
#print axioms wRows_computes
#print axioms sRows_computes
#print axioms wRows_ctx
#print axioms sRows_ctx
#print axioms blocksW_eq
#print axioms lookup_rows
#print axioms openB_pair
#print axioms fullBitsW_computes
#print axioms fullBitsW_ctx
#print axioms labelBitsW_computes
#print axioms labelBitsW_eq
#print axioms meetsW_computes
#print axioms meetsW_eq
#print axioms restB_computes
#print axioms restB_pair
#print axioms restMaskW_computes
#print axioms restMaskW_ctx
#print axioms cheapestOf_foldr
#print axioms cheapestOf_foldl
#print axioms chStep_fold_mem
#print axioms cheapestOf_mem
#print axioms decode_nil
#print axioms decode_lookup
#print axioms chOp_computes
#print axioms chOp_pair
#print axioms cheapW_computes
#print axioms cheapW_eq
#print axioms dropW_computes
#print axioms dropW_eq
#print axioms setW_computes
#print axioms setW_eq
#print axioms scanOp_computes
#print axioms scanOp_pair
#print axioms scanStep_length
#print axioms scanStep_iter_length
#print axioms scanOp_item
#print axioms fold_scan
#print axioms scan_iter
#print axioms scanCtxW_computes
#print axioms acc0_computes
#print axioms selW_computes
#print axioms scanCtxW_ctx
#print axioms selW_ctx
#print axioms bundleOp_computes
#print axioms labelBits_length
#print axioms bundleLabel_members
#print axioms bundleOp_pair
#print axioms labelListW_computes
#print axioms selectedMask_length
#print axioms labelsS_ctx
#print axioms labelListW_ctx
#print axioms siteOp_computes
#print axioms sitesW_computes
#print axioms siteOp_pair
#print axioms sitesW_ctx
#print axioms memB_computes
#print axioms memB_pair
#print axioms centersM
#print axioms centersM_computes
#print axioms centersM_ctx
#print axioms centersM_tm2

end KMeansRuntime.Centers
