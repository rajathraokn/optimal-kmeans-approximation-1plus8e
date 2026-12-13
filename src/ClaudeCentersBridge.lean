import ClaudeStateLayoutBridge
import ClaudeCentersSource
import OrderedSelection

/-!
# The centers of the program's plan, read from state words

Project Lean 4.20.1. `ClaudeCentersSource` is compiled from the same source on this toolchain and on
OpenAI's pinned Lean 4.34.1. This file proves that its word function `centersWord` computes the
centers of the project's plan on state words.

* `ctxOf U d`: the context of a prepared run `U` (points, labels, copies, client mask, initial state
  word, radii `U.radius d`, fallback label, points of the labels).
* `fullBits_ctx`, `restBit_ctx`: on a state word, the opened labels are `integralSites` of the
  active copies, and `restBit` is membership in the set `rest` of `packClients`.
* `scanStep_mask`, `scan_iterate`, `selectedMask_ctx`: the scan on masks is the project's
  `KMeansCompletion.scan` with `sortedPick` (`cheapestOf_map`, `members_mask`); `selectedMask` is the
  mask of `packClients`.
* `bundleLabel_ctx`: `bundleLabel` is `bundleCenter`.
* `labelList_mem`, `labelList_mem_phys`: the labels of `labelList` are the values of
  `physicalCenters`.
* `centersWord_stateWord`: **`centersWord (ctxOf U d) (stateWord x)` is the mask of
  `(physicalCenters U.clients U.initial.old (U.radius d) U.fallback x).image U.site`** (for any
  decidable equality on the points used by `image`).
* `program_centers_stateWord`: for the plan of the program on every grid family and hard
  restriction, `centersWord (ctxOf U I.d)` maps the state word of every state to the mask of its
  centers: the centers hypothesis `centersOf G (code G x) = codeF (P.centers x)` of `SamplerRun`
  with `code = stateWord` and `codeF = mask`.
* `programCenters`, `programCenters_stateWord`: the same clause for one word function of `G` that
  does not depend on the proof of `HardRestriction`.

The Lean 4.34.1 machine for `centersWord` on `pairBits (ctxWord c, w)` is
`ClaudeCentersMachine`; the context word `ctxWord (ctxOf U I.d)` must be written from the grid word
by the grid machine.
-/

namespace KMeansRuntime.Centers
open KMeansPhysicalCopies KMeansRuntime.StateWord

/-! ## Bit lists -/

theorem range_map {k : ℕ} {α : Type*} (g : ℕ → α) :
    (List.range k).map g = List.ofFn (fun i : Fin k => g i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem any_ofFn {k : ℕ} {α : Type*} (f : Fin k → α) (p : α → Bool) :
    (List.ofFn f).any p = true ↔ ∃ i, p (f i) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨i, hp⟩
  · rintro ⟨i, hp⟩
    exact ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, hp⟩

theorem zipWith_ofFn {k : ℕ} {α β γ : Type*} (g : α → β → γ) (a : Fin k → α) (b : Fin k → β) :
    List.zipWith g (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => g (a i) (b i)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_zipWith]

theorem meets_ofFn {k : ℕ} (a b : Fin k → Bool) :
    meets (List.ofFn a) (List.ofFn b) = true ↔ ∃ i, a i = true ∧ b i = true := by
  rw [meets, zipWith_ofFn, any_ofFn]
  simp only [id, Bool.and_eq_true]

theorem zipWith_flatten (g : Bool → Bool → Bool) : ∀ (L₁ L₂ : List (List Bool)),
    L₁.map List.length = L₂.map List.length →
    List.zipWith g L₁.flatten L₂.flatten = (List.zipWith (List.zipWith g) L₁ L₂).flatten
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | r :: L₁, s :: L₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.flatten_cons, List.flatten_cons, List.zipWith_append h.1,
      zipWith_flatten g L₁ L₂ h.2, List.zipWith_cons_cons, List.flatten_cons]

theorem getD_ofFn {k : ℕ} (f : Fin k → Bool) (i : ℕ) :
    (List.ofFn f)[i]?.getD false = if h : i < k then f ⟨i, h⟩ else false := by
  rw [List.getElem?_ofFn]
  split <;> rfl

/-- The members of a mask, in increasing order, are the sorted elements of the set. -/
theorem members_mask {k : ℕ} (C : Finset (Fin k)) :
    members (KMeansHistory.mask C) = (C.sort (· ≤ ·)).map Fin.val := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact List.pairwise_lt_range.sublist List.filter_sublist
  · exact (Finset.sortedLT_sort C).pairwise.map Fin.val (fun a b h => h)
  · intro v
    simp only [members, KMeansHistory.mask, List.mem_filter, List.mem_range, List.length_ofFn,
      List.mem_map, Finset.mem_sort, getD_ofFn]
    constructor
    · rintro ⟨hv, hb⟩
      rw [dif_pos hv] at hb
      exact ⟨⟨v, hv⟩, of_decide_eq_true hb, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, by rw [dif_pos i.isLt]; exact decide_eq_true hi⟩

theorem mem_members_mask {k : ℕ} (C : Finset (Fin k)) (v : ℕ) :
    v ∈ members (KMeansHistory.mask C) ↔ ∃ i ∈ C, i.val = v := by
  rw [members_mask]
  simp only [List.mem_map, Finset.mem_sort]

theorem mask_eq_ofFn {k : ℕ} (C : Finset (Fin k)) (P : Fin k → Bool)
    (h : ∀ i, P i = true ↔ i ∈ C) : List.ofFn P = KMeansHistory.mask C := by
  unfold KMeansHistory.mask
  congr 1
  funext i
  exact Bool.eq_iff_iff.mpr ((h i).trans (decide_eq_true_iff).symm)

theorem length_mask {k : ℕ} (C : Finset (Fin k)) : (KMeansHistory.mask C).length = k := by
  simp [KMeansHistory.mask]

theorem getD_mask {k : ℕ} (C : Finset (Fin k)) (i : Fin k) :
    (KMeansHistory.mask C)[i.val]?.getD false = decide (i ∈ C) := by
  rw [KMeansHistory.mask, getD_ofFn, dif_pos i.isLt]

/-! ## Rows of state words -/

theorem chunkRows_rowLayout {m Δ : ℕ} (b : Fin m → Fin Δ → Bool) :
    Sampler.chunkRows Δ m (Layout.rowLayout m Δ b) = List.ofFn (fun f => List.ofFn (b f)) := by
  unfold Sampler.chunkRows
  congr 1
  funext f
  have hk : ∀ r ∈ List.ofFn (fun f => List.ofFn fun j => b f j), r.length = Δ := by
    intro r hr
    obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hr
    exact List.length_ofFn
  rw [Nat.mul_comm]
  unfold Layout.rowLayout
  rw [flatten_row _ f.val hk (by simp), List.getElem_ofFn]

theorem rowLayout_inj {m Δ : ℕ} {b₁ b₂ : Fin m → Fin Δ → Bool} :
    Layout.rowLayout m Δ b₁ = Layout.rowLayout m Δ b₂ ↔ b₁ = b₂ := by
  constructor
  · intro h
    have h2 := congrArg (Sampler.chunkRows Δ m) h
    rw [chunkRows_rowLayout, chunkRows_rowLayout] at h2
    funext f
    exact List.ofFn_injective (congrFun (List.ofFn_injective h2) f)
  · rintro rfl
    rfl

theorem meets_rowLayout {m Δ : ℕ} (b₁ b₂ : Fin m → Fin Δ → Bool) :
    meets (Layout.rowLayout m Δ b₁) (Layout.rowLayout m Δ b₂) = true ↔
      ∃ f j, b₁ f j = true ∧ b₂ f j = true := by
  unfold meets Layout.rowLayout
  rw [zipWith_flatten _ _ _ (by simp [List.map_ofFn, Function.comp_def]), List.any_flatten,
    zipWith_ofFn, any_ofFn]
  simp only [zipWith_ofFn, any_ofFn, id, Bool.and_eq_true]

theorem rowLayout_mem_inj {m Δ : ℕ} {S T : Finset (Fin m × Fin Δ)} :
    Layout.rowLayout m Δ (fun f j => decide ((f, j) ∈ S)) =
      Layout.rowLayout m Δ (fun f j => decide ((f, j) ∈ T)) ↔ S = T := by
  rw [rowLayout_inj]
  constructor
  · intro h
    ext ⟨f, j⟩
    have := congrFun (congrFun h f) j
    simpa using this
  · rintro rfl
    rfl

/-! ## The context of a prepared run -/

variable {m n Δ : ℕ}

/-- The context of a prepared run `U` with rational distances `d`. -/
noncomputable def ctxOf (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ) : Ctx where
  n := n
  m := m
  Δ := Δ
  clients := KMeansHistory.mask U.clients
  start := stateWord U.initial
  radius := List.ofFn (fun j => U.radius d j)
  fallback := U.fallback
  site := List.ofFn (fun f => (U.site f : ℕ))

theorem actRow_ctx (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ)
    (x : State (Fin m) (Fin n) Δ) :
    actRow (ctxOf U d) (stateWord x) =
      Layout.rowLayout m Δ (fun f j => decide ((f, j) ∈ x.active)) :=
  activeRow_stateWord x

theorem oldRow_ctx (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ)
    (x : State (Fin m) (Fin n) Δ) (j : Fin n) :
    oldRow (ctxOf U d) (stateWord x) j =
      Layout.rowLayout m Δ (fun f k => decide ((f, k) ∈ x.old j)) :=
  oldRow_stateWord x j

theorem origRow_ctx (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ) (j : Fin n) :
    origRow (ctxOf U d) j = Layout.rowLayout m Δ (fun f k => decide ((f, k) ∈ U.initial.old j)) :=
  oldRow_stateWord U.initial j

theorem price_ctx (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ) (i : Fin n) :
    price (ctxOf U d) i.val = U.radius d i := by
  show (List.ofFn (fun j => U.radius d j)).getD i.val 0 = U.radius d i
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
  rfl

theorem site_ctx (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ) (f : Fin m) :
    (ctxOf U d).site.getD f.val 0 = (U.site f).val := by
  show (List.ofFn (fun f => (U.site f : ℕ))).getD f.val 0 = (U.site f).val
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos f.isLt]
  rfl

/-! ## Opened labels and the set `rest` -/

theorem mem_integralSites {F : Type*} [DecidableEq F] {Δ : ℕ} (A : Finset (Copy F Δ)) (f : F) :
    f ∈ integralSites A ↔ (∃ j, (f, j) ∈ A) ∧ ∀ j, (f, j) ∈ A := by
  unfold integralSites copySlots
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨g, j⟩, ha, rfl⟩, hs⟩
    exact ⟨⟨j, ha⟩, fun k => hs (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
      Finset.mem_univ k⟩)⟩
  · rintro ⟨⟨j, hj⟩, hall⟩
    refine ⟨⟨(f, j), hj, rfl⟩, ?_⟩
    rintro ⟨g, k⟩ ha
    obtain ⟨h1, -⟩ := Finset.mem_product.mp ha
    rw [Finset.mem_singleton] at h1
    subst h1
    exact hall k

theorem mem_copySlots {F : Type*} [DecidableEq F] {Δ : ℕ} (f : F) (a : Copy F Δ) :
    a ∈ copySlots Δ f ↔ a.1 = f := by
  unfold copySlots
  rw [Finset.mem_product, Finset.mem_singleton]
  exact and_iff_left (Finset.mem_univ _)

theorem openBit_ofFn {Δ : ℕ} (h : Fin Δ → Bool) :
    openBit Δ (List.ofFn h) = true ↔ 0 < Δ ∧ ∀ j, h j = true := by
  unfold openBit
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hΔ, he⟩
    exact ⟨hΔ, fun j => (List.eq_replicate_iff.mp he).2 (h j) (List.mem_ofFn.mpr ⟨j, rfl⟩)⟩
  · rintro ⟨hΔ, hall⟩
    refine ⟨hΔ, List.eq_replicate_iff.mpr ⟨List.length_ofFn, fun b hb => ?_⟩⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    exact hall j

theorem fullBits_ctx {iF : DecidableEq (Fin m)} (U : PreparedRun (Fin m) (Fin n) Δ)
    (d : Fin n → Fin n → ℚ) (x : State (Fin m) (Fin n) Δ) :
    fullBits (ctxOf U d) (stateWord x) =
      List.ofFn (fun f : Fin m => decide (f ∈ integralSites x.active)) := by
  show (Sampler.chunkRows Δ m (actRow (ctxOf U d) (stateWord x))).map (openBit Δ) = _
  rw [actRow_ctx, chunkRows_rowLayout, List.map_ofFn]
  congr 1
  funext f
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, openBit_ofFn, decide_eq_true_iff, mem_integralSites]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hΔ, hall⟩
    exact ⟨⟨⟨0, hΔ⟩, hall _⟩, hall⟩
  · rintro ⟨⟨j, _⟩, hall⟩
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt, hall⟩

theorem labelBits_orig (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ) (j : Fin n) :
    labelBits (ctxOf U d) (origRow (ctxOf U d) j) =
      List.ofFn (fun f : Fin m => decide (∃ k, (f, k) ∈ U.initial.old j)) := by
  show (Sampler.chunkRows Δ m (origRow (ctxOf U d) j)).map (fun b => b.any id) = _
  rw [origRow_ctx, chunkRows_rowLayout, List.map_ofFn]
  congr 1
  funext f
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, any_ofFn]
  simp

theorem restBit_ctx {iF : DecidableEq (Fin m)} {iC : DecidableEq (Copy (Fin m) Δ)}
    (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ)
    (x : State (Fin m) (Fin n) Δ) (j : Fin n) :
    restBit (ctxOf U d) (stateWord x) j = true ↔
      j ∈ U.clients ∧ x.old j = U.initial.old j ∧
        Disjoint (U.initial.old j) ((integralSites x.active).biUnion (copySlots Δ)) := by
  unfold restBit
  have hc : (ctxOf U d).clients[j.val]?.getD false = decide (j ∈ U.clients) :=
    getD_mask U.clients j
  have hrow : decide (oldRow (ctxOf U d) (stateWord x) j = origRow (ctxOf U d) j) =
      decide (x.old j = U.initial.old j) := by
    rw [oldRow_ctx, origRow_ctx]
    exact decide_eq_decide.mpr rowLayout_mem_inj
  rw [hc, hrow, labelBits_orig, fullBits_ctx (iF := iF)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  rw [← Bool.not_eq_true, meets_ofFn, Finset.disjoint_left]
  simp only [decide_eq_true_eq, Finset.mem_biUnion, mem_copySlots]
  constructor
  · intro h ⟨f, k⟩ hk ⟨g, hg, hfg⟩
    have e : f = g := hfg
    subst e
    exact h ⟨f, ⟨k, hk⟩, hg⟩
  · rintro h ⟨f, ⟨k, hk⟩, hf⟩
    exact h hk ⟨f, hf, rfl⟩

theorem restMask_ctx {iF : DecidableEq (Fin m)} {iC : DecidableEq (Copy (Fin m) Δ)}
    (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ)
    (x : State (Fin m) (Fin n) Δ) (R : Finset (Fin n))
    (hR : ∀ j, j ∈ R ↔ j ∈ U.clients ∧ x.old j = U.initial.old j ∧
      Disjoint (U.initial.old j) ((integralSites x.active).biUnion (copySlots Δ))) :
    restMask (ctxOf U d) (stateWord x) = KMeansHistory.mask R := by
  show (List.range n).map (restBit (ctxOf U d) (stateWord x)) = _
  rw [range_map]
  exact mask_eq_ofFn R _ (fun j => (restBit_ctx (iF := iF) (iC := iC) U d x j).trans (hR j).symm)

/-! ## The scan -/

theorem cheapestOf_map (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ)
    (l : List (Fin n)) :
    cheapestOf (price (ctxOf U d)) (l.map Fin.val) =
      (KMeansHistory.cheapest (U.radius d) l).map Fin.val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, cheapestOf, KMeansHistory.cheapest, ih]
    cases KMeansHistory.cheapest (U.radius d) l with
    | none => rfl
    | some b =>
      simp only [Option.map_some, price_ctx]
      split_ifs <;> rfl

theorem meets_orig (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ) (i j : Fin n) :
    meets (origRow (ctxOf U d) i) (origRow (ctxOf U d) j) = true ↔
      ¬Disjoint (U.initial.old i) (U.initial.old j) := by
  rw [origRow_ctx, origRow_ctx, meets_rowLayout, Finset.not_disjoint_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨f, k, h1, h2⟩
    exact ⟨(f, k), h1, h2⟩
  · rintro ⟨⟨f, k⟩, h1, h2⟩
    exact ⟨f, k, h1, h2⟩

theorem dropMeeting_mask (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ)
    (i : Fin n) (C D : Finset (Fin n))
    (hD : ∀ j, j ∈ D ↔ j ∈ C ∧ Disjoint (U.initial.old i) (U.initial.old j)) :
    dropMeeting (ctxOf U d) i (KMeansHistory.mask C) = KMeansHistory.mask D := by
  unfold dropMeeting
  rw [length_mask, range_map]
  apply mask_eq_ofFn
  intro j
  rw [getD_mask, hD, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', ← Bool.not_eq_true,
    meets_orig, not_not]

theorem setBit_mask (i : Fin n) (A B : Finset (Fin n)) (hB : ∀ j, j ∈ B ↔ j ∈ A ∨ j = i) :
    setBit i (KMeansHistory.mask A) = KMeansHistory.mask B := by
  unfold setBit
  rw [length_mask, range_map]
  apply mask_eq_ofFn
  intro j
  rw [getD_mask, hB, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, Fin.ext_iff]

/-- One step of the scan on masks: when there are candidates, pick the first candidate of least
radius (`sortedPick`), select it and drop the candidates meeting it. -/
theorem scanStep_mask (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ)
    (C A : Finset (Fin n)) (h : C.Nonempty) (C' A' : Finset (Fin n))
    (hC : ∀ j, j ∈ C' ↔ j ∈ C ∧ Disjoint
      (U.initial.old (KMeansHistory.sortedPick C (U.radius d) (C.min' h))) (U.initial.old j))
    (hA : ∀ j, j ∈ A' ↔ j ∈ A ∨ j = KMeansHistory.sortedPick C (U.radius d) (C.min' h)) :
    scanStep (ctxOf U d) (KMeansHistory.mask C, KMeansHistory.mask A) =
      (KMeansHistory.mask C', KMeansHistory.mask A') := by
  have hpick : cheapestOf (price (ctxOf U d)) (members (KMeansHistory.mask C)) =
      some (KMeansHistory.sortedPick C (U.radius d) (C.min' h)).val := by
    rw [members_mask, cheapestOf_map]
    cases hc : KMeansHistory.cheapest (U.radius d) (C.sort (· ≤ ·)) with
    | none =>
      exfalso
      have hnil := (KMeansHistory.cheapest_none_iff (U.radius d) _).mp hc
      have hmem : C.min' h ∈ C.sort (· ≤ ·) := (Finset.mem_sort _).mpr (C.min'_mem h)
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    | some b =>
      show some b.val = some ((KMeansHistory.cheapest (U.radius d) (C.sort (· ≤ ·))).getD _).val
      rw [hc]
      rfl
  unfold scanStep
  simp only []
  rw [hpick]
  simp only []
  rw [dropMeeting_mask U d _ C C' hC, setBit_mask _ A A' hA]

theorem scanStep_empty (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ)
    (st : List Bool × List Bool) (h : members st.1 = []) :
    scanStep (ctxOf U d) st = st := by
  unfold scanStep
  rw [h]
  rfl

theorem scan_empty {J A : Type*} [LinearOrder J] [DecidableEq A] (unit : J → Finset A)
    (radius : J → ℚ) (k : ℕ) : KMeansCompletion.scan unit radius k ∅ = ∅ := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [KMeansCompletion.scan, dif_neg Finset.not_nonempty_empty]

/-- **The scan on masks is the project's scan.** After `k` steps from the candidates `C` and the
selected set `A`, the selected mask is the mask of `A ∪ scan k C`. -/
theorem scan_iterate {iC : DecidableEq (Copy (Fin m) Δ)} (U : PreparedRun (Fin m) (Fin n) Δ)
    (d : Fin n → Fin n → ℚ) :
    ∀ (k : ℕ) (C A : Finset (Fin n)), ∃ C' : Finset (Fin n),
      (scanStep (ctxOf U d))^[k] (KMeansHistory.mask C, KMeansHistory.mask A) =
        (KMeansHistory.mask C',
          KMeansHistory.mask (A ∪ KMeansCompletion.scan U.initial.old (U.radius d) k C)) := by
  intro k
  induction k with
  | zero =>
    intro C A
    refine ⟨C, ?_⟩
    simp [KMeansCompletion.scan]
  | succ k ih =>
    intro C A
    rw [Function.iterate_succ_apply]
    by_cases h : C.Nonempty
    · let i := KMeansHistory.sortedPick C (U.radius d) (C.min' h)
      let C₁ := C.filter (fun j => Disjoint (U.initial.old i) (U.initial.old j))
      rw [scanStep_mask U d C A h C₁ (insert i A) (fun j => by simp [C₁, i])
        (fun j => by simp [i, or_comm])]
      obtain ⟨C', hC'⟩ := ih C₁ (insert i A)
      refine ⟨C', ?_⟩
      rw [hC']
      congr 2
      rw [KMeansCompletion.scan, dif_pos h]
      ext j
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    · have hC : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst hC
      rw [scanStep_empty U d _ (by rw [members_mask]; simp)]
      obtain ⟨C', hC'⟩ := ih ∅ A
      refine ⟨C', ?_⟩
      rw [hC', scan_empty, scan_empty]

theorem foldl_const {α β : Type*} (g : α → α) : ∀ (l : List β) (s : α),
    l.foldl (fun st _ => g st) s = g^[l.length] s
  | [], _ => rfl
  | _ :: l, s => by
    rw [List.foldl_cons, foldl_const g l (g s), List.length_cons, Function.iterate_succ_apply]

/-- `selectedMask` is the mask of the clients selected by `packClients`. -/
theorem selectedMask_ctx {iF : DecidableEq (Fin m)} {iC : DecidableEq (Copy (Fin m) Δ)}
    (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ)
    (x : State (Fin m) (Fin n) Δ) :
    selectedMask (ctxOf U d) (stateWord x) = KMeansHistory.mask
      (packClients (intact U.clients U.initial.old x.old) U.initial.old (U.radius d)
        ((integralSites x.active).biUnion (copySlots Δ))) := by
  let R := (intact U.clients U.initial.old x.old).filter
    (fun j => Disjoint (U.initial.old j) ((integralSites x.active).biUnion (copySlots Δ)))
  have hR : restMask (ctxOf U d) (stateWord x) = KMeansHistory.mask R :=
    restMask_ctx (iF := iF) (iC := iC) U d x R
      (fun j => by simp [R, intact, Finset.mem_filter, and_assoc])
  have h0 : List.replicate n false = KMeansHistory.mask (∅ : Finset (Fin n)) := by
    unfold KMeansHistory.mask
    simp
  unfold selectedMask
  rw [hR, foldl_const]
  show ((scanStep (ctxOf U d))^[(members (KMeansHistory.mask R)).length]
    (KMeansHistory.mask R, List.replicate n false)).2 = _
  rw [h0, members_mask, List.length_map, Finset.length_sort]
  obtain ⟨C', hC'⟩ := scan_iterate (iC := iC) U d R.card R ∅
  rw [hC', Finset.empty_union]
  rfl

/-! ## Bundle centers and labels -/

theorem bundleCenter_le {F V : Type*} [LinearOrder F] (fallback : F) (site : V → F)
    (N : Finset V) {t : V} (ht : t ∈ N) : bundleCenter fallback site N ≤ site t := by
  unfold bundleCenter
  split
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem site ht)
  · next h => exact absurd ⟨site t, Finset.mem_image_of_mem site ht⟩ h

theorem bundleCenter_empty {F V : Type*} [LinearOrder F] (fallback : F) (site : V → F)
    (N : Finset V) (h : ¬N.Nonempty) : bundleCenter fallback site N = fallback := by
  unfold bundleCenter
  split
  · next h' => exact absurd (Finset.image_nonempty.mp h') h
  · rfl

theorem find?_range_least {k : ℕ} (p : ℕ → Bool) (g : ℕ) (hg : g < k) (hpg : p g = true)
    (hmin : ∀ f, p f = true → g ≤ f) : (List.range k).find? p = some g := by
  rw [List.find?_range_eq_some]
  refine ⟨hpg, List.mem_range.mpr hg, fun f hf => ?_⟩
  cases hb : p f with
  | false => rfl
  | true => exact absurd (hmin f hb) (Nat.not_le.mpr hf)

theorem find?_range_none' {k : ℕ} (p : ℕ → Bool) (h : ∀ f, f < k → p f = false) :
    (List.range k).find? p = none := by
  rw [List.find?_range_eq_none]
  intro f hf
  rw [h f hf]
  rfl

theorem mem_members_ofFn {k : ℕ} (P : Fin k → Bool) (v : ℕ) :
    v ∈ members (List.ofFn P) ↔ ∃ i : Fin k, P i = true ∧ i.val = v := by
  unfold members
  rw [List.mem_filter, List.mem_range, List.length_ofFn, getD_ofFn]
  constructor
  · rintro ⟨hv, hb⟩
    rw [dif_pos hv] at hb
    exact ⟨⟨v, hv⟩, hb, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, by rw [dif_pos i.isLt]; exact hi⟩

/-- `bundleLabel` of the original row of a client is the label `bundleCenter` of its copies. -/
theorem bundleLabel_ctx (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ) (j : Fin n) :
    bundleLabel (ctxOf U d) (origRow (ctxOf U d) j) =
      (bundleCenter U.fallback Prod.fst (U.initial.old j)).val := by
  have hp : ∀ f : ℕ, (labelBits (ctxOf U d) (origRow (ctxOf U d) j))[f]?.getD false = true ↔
      ∃ hf : f < m, ∃ k, ((⟨f, hf⟩ : Fin m), k) ∈ U.initial.old j := by
    intro f
    rw [labelBits_orig, getD_ofFn]
    by_cases hf : f < m
    · rw [dif_pos hf, decide_eq_true_iff]
      exact ⟨fun h => ⟨hf, h⟩, fun ⟨_, h⟩ => h⟩
    · rw [dif_neg hf]
      exact ⟨fun h => absurd h Bool.false_ne_true, fun ⟨h, _⟩ => absurd h hf⟩
  show ((List.range m).find? (fun f => (labelBits (ctxOf U d) (origRow (ctxOf U d) j))[f]?.getD
    false)).getD U.fallback.val = _
  by_cases hne : (U.initial.old j).Nonempty
  · obtain ⟨t, ht, hts⟩ := bundleCenter_mem U.fallback Prod.fst (U.initial.old j) hne
    have h1 : (labelBits (ctxOf U d) (origRow (ctxOf U d) j))[
        (bundleCenter U.fallback Prod.fst (U.initial.old j)).val]?.getD false = true := by
      refine (hp _).mpr ⟨Fin.isLt _, t.2, ?_⟩
      rw [Fin.eta, ← hts]
      exact ht
    have h2 : ∀ f, (labelBits (ctxOf U d) (origRow (ctxOf U d) j))[f]?.getD false = true →
        (bundleCenter U.fallback Prod.fst (U.initial.old j)).val ≤ f := by
      intro f hf
      obtain ⟨hfm, k', hk'⟩ := (hp f).mp hf
      exact Fin.le_iff_val_le_val.mp (bundleCenter_le U.fallback Prod.fst (U.initial.old j) hk')
    rw [find?_range_least (fun f => (labelBits (ctxOf U d) (origRow (ctxOf U d) j))[f]?.getD false)
      _ (Fin.isLt _) h1 h2]
    rfl
  · have h3 : ∀ f, f < m → (labelBits (ctxOf U d) (origRow (ctxOf U d) j))[f]?.getD false =
        false := by
      intro f _
      cases hb : (labelBits (ctxOf U d) (origRow (ctxOf U d) j))[f]?.getD false with
      | false => rfl
      | true =>
        obtain ⟨hfm, k', hk'⟩ := (hp f).mp hb
        exact absurd ⟨_, hk'⟩ hne
    rw [find?_range_none' (fun f => (labelBits (ctxOf U d) (origRow (ctxOf U d) j))[f]?.getD false)
      h3, bundleCenter_empty U.fallback Prod.fst (U.initial.old j) hne]
    rfl

/-- **The labels of the centers.** A number is in `labelList` exactly when it is the value of a
label of `centers`, for the arguments of `physicalCenters` (any decidable equalities). -/
theorem labelList_mem {iF : DecidableEq (Fin m)} {iC : DecidableEq (Copy (Fin m) Δ)}
    (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ)
    (x : State (Fin m) (Fin n) Δ) (v : ℕ) :
    v ∈ labelList (ctxOf U d) (stateWord x) ↔
      ∃ f ∈ centers (intact U.clients U.initial.old x.old) U.initial.old (U.radius d) Prod.fst
        (copySlots Δ) (integralSites x.active) U.fallback, f.val = v := by
  have hS : ∀ v, v ∈ members (fullBits (ctxOf U d) (stateWord x)) ++
      (members (selectedMask (ctxOf U d) (stateWord x))).map
        (fun i => bundleLabel (ctxOf U d) (origRow (ctxOf U d) i)) ↔
      ∃ f ∈ baseCenters (intact U.clients U.initial.old x.old) U.initial.old (U.radius d) Prod.fst
        (copySlots Δ) (integralSites x.active) U.fallback, f.val = v := by
    intro v
    rw [List.mem_append, fullBits_ctx (iF := iF), mem_members_ofFn,
      selectedMask_ctx (iF := iF) (iC := iC), members_mask]
    unfold baseCenters
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_union, Finset.mem_image,
      decide_eq_true_eq]
    constructor
    · rintro (⟨f, hf, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
      · exact ⟨f, Or.inl hf, rfl⟩
      · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, (bundleLabel_ctx U d i).symm⟩
    · rintro ⟨f, hf | ⟨i, hi, rfl⟩, rfl⟩
      · exact Or.inl ⟨f, hf, rfl⟩
      · exact Or.inr ⟨i.val, ⟨i, hi, rfl⟩, bundleLabel_ctx U d i⟩
  have key : ∀ (L : List ℕ) (B : Finset (Fin m)), (∀ v, v ∈ L ↔ ∃ f ∈ B, f.val = v) →
      (v ∈ (if L.isEmpty then [(U.fallback : ℕ)] else L) ↔
        ∃ f ∈ (if B.Nonempty then B else {U.fallback}), f.val = v) := by
    intro L B hLB
    by_cases hB : B.Nonempty
    · rw [if_pos hB]
      have hL : L ≠ [] := by
        obtain ⟨f, hf⟩ := hB
        intro h
        have hm := (hLB f.val).mpr ⟨f, hf, rfl⟩
        rw [h] at hm
        exact List.not_mem_nil hm
      rw [if_neg (fun h => hL (List.isEmpty_iff.mp h))]
      exact hLB v
    · rw [if_neg hB]
      cases L with
      | nil =>
        rw [if_pos List.isEmpty_nil]
        simp only [List.mem_singleton, Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨U.fallback, rfl, rfl⟩
        · rintro ⟨f, rfl, rfl⟩
          rfl
      | cons w L' =>
        exfalso
        obtain ⟨f, hf, -⟩ := (hLB w).mp List.mem_cons_self
        exact hB ⟨f, hf⟩
  exact key _ _ hS

/-- `labelList_mem` for `physicalCenters`. -/
theorem labelList_mem_phys (U : PreparedRun (Fin m) (Fin n) Δ) (d : Fin n → Fin n → ℚ)
    (x : State (Fin m) (Fin n) Δ) (v : ℕ) :
    v ∈ labelList (ctxOf U d) (stateWord x) ↔
      ∃ f ∈ physicalCenters U.clients U.initial.old (U.radius d) U.fallback x, f.val = v := by
  unfold physicalCenters
  exact labelList_mem U d x v

/-! ## The mask of the centers -/

/-- **The centers of a state from its state word.** -/
theorem centersWord_stateWord {iN : DecidableEq (Fin n)} (U : PreparedRun (Fin m) (Fin n) Δ)
    (d : Fin n → Fin n → ℚ) (x : State (Fin m) (Fin n) Δ) :
    centersWord (ctxOf U d) (stateWord x) = KMeansHistory.mask
      ((physicalCenters U.clients U.initial.old (U.radius d) U.fallback x).image U.site) := by
  unfold centersWord
  rw [show (ctxOf U d).n = n from rfl, range_map]
  apply mask_eq_ofFn
  intro p
  rw [List.any_eq_true, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, hp⟩
    obtain ⟨f, hf, rfl⟩ := (labelList_mem_phys U d x v).mp hv
    rw [site_ctx, beq_iff_eq] at hp
    exact ⟨f, hf, Fin.ext hp⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f.val, (labelList_mem_phys U d x f.val).mpr ⟨f, hf, rfl⟩, ?_⟩
    rw [site_ctx, beq_iff_eq]

/-! ## The centers hypothesis of `SamplerRun` -/

/-- **The centers of the program's plan from state words.** For every grid family and hard
restriction `G`, with `U` the prepared run and `P` the plan of the program on `G`,
`centersWord (ctxOf U I.d)` maps the state word of every state to the mask of its centers. This is
the hypothesis `centersOf G (code G x) = codeF (P.centers x)` of `SamplerRun` with
`code G = stateWord`, `codeF = mask` and `centersOf G = centersWord (ctxOf U I.d)`. -/
theorem program_centers_stateWord {ε : ℝ} (I : KMeansHistory.MetricInput) (A : RandomAccuracy ε)
    (grids : I.BudgetedGrids A.plan)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G) :
    letI : MetricSpace (Fin I.n) := I.space
    let U := (grids.build G hg).run
    let S := A.plan.schedule
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S (S.threshold A.plan.error)
    ∀ x : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent),
      centersWord (ctxOf U I.d) (stateWord x) = KMeansHistory.mask (P.centers x) := by
  intro U S P x
  exact centersWord_stateWord U I.d x

/-- The centers word function of the program on a grid family: `centersWord` of the context of the
prepared run on hard restrictions, and the empty word elsewhere. It does not depend on the proof
of `HardRestriction`. -/
noncomputable def programCenters {ε : ℝ} (I : KMeansHistory.MetricInput) (A : RandomAccuracy ε)
    (grids : I.BudgetedGrids A.plan) (G : Finset (Fin I.n)) (w : List Bool) : List Bool := by
  classical
  letI : MetricSpace (Fin I.n) := I.space
  exact if hg : HardRestriction I.clients I.facilities I.k G then
    centersWord (ctxOf (grids.build G hg).run I.d) w else []

/-- The clause `∀ x, centersOf G (code G x) = codeF (P.centers x)` of `SamplerRun`, with
`centersOf = programCenters I A grids`, `code G = stateWord` and `codeF = mask`. -/
theorem programCenters_stateWord {ε : ℝ} (I : KMeansHistory.MetricInput) (A : RandomAccuracy ε)
    (grids : I.BudgetedGrids A.plan)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G) :
    letI : MetricSpace (Fin I.n) := I.space
    let U := (grids.build G hg).run
    let S := A.plan.schedule
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S (S.threshold A.plan.error)
    ∀ x : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent),
      programCenters I A grids G (stateWord x) = KMeansHistory.mask (P.centers x) := by
  intro U S P x
  unfold programCenters
  rw [dif_pos hg]
  exact program_centers_stateWord I A grids G hg x

#print axioms range_map
#print axioms any_ofFn
#print axioms zipWith_ofFn
#print axioms meets_ofFn
#print axioms zipWith_flatten
#print axioms members_mask
#print axioms mask_eq_ofFn
#print axioms chunkRows_rowLayout
#print axioms rowLayout_inj
#print axioms meets_rowLayout
#print axioms ctxOf
#print axioms fullBits_ctx
#print axioms restBit_ctx
#print axioms restMask_ctx
#print axioms cheapestOf_map
#print axioms dropMeeting_mask
#print axioms setBit_mask
#print axioms scanStep_mask
#print axioms scan_iterate
#print axioms selectedMask_ctx
#print axioms bundleLabel_ctx
#print axioms labelList_mem
#print axioms centersWord_stateWord
#print axioms bundleCenter_le
#print axioms bundleCenter_empty
#print axioms find?_range_least
#print axioms find?_range_none'
#print axioms mem_members_ofFn
#print axioms labelList_mem_phys
#print axioms program_centers_stateWord
#print axioms programCenters
#print axioms programCenters_stateWord

end KMeansRuntime.Centers
