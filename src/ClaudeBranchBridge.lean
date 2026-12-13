import ClaudeStateLayoutBridge
import ClaudeBranchSource
import OrderedRound

/-!
# The successor state word of one executed branch of `orderedRound`

Project Lean 4.20.1. `ClaudeBranchSource` is compiled from the same source on this toolchain and
on OpenAI's pinned Lean 4.34.1, where the machines compute its functions. This file proves that
those word functions compute the project's transition `applyDraw` on the state words of
`ClaudeStateWord`, and the atoms of the branch law of `orderedRound` at a realized graph.

* `graphWord G`, `balWord raw`, `actWord raw`, `sampleWord w`: the encodings of a realized graph
  and of the samples of the two branch laws.
* `capOf B Δ = (⌊B * Δ⌋ + 1).toNat`: the threshold `B` as the integer that the comparisons need
  (`capOf_spec`: `B * Δ < r ↔ capOf B Δ ≤ r` for every natural `r`).
* `stateWord_applyDraw` (**first theorem**): for every state `S`, threshold `B`, graph `G` and sample
  `w`, `stateWord (applyDraw S B (G, w)) = succWord m Δ (capOf B Δ) (stateWord S) (graphWord G)
  (sampleWord w)`. No hypothesis: the fallback of `applyDraw` is part of the word function, and
  the instances `DecidableEq (Fin m)` and `LinearOrder (Copy (Fin m) Δ)` are arbitrary (in
  `orderedRound` they come from `LinearOrder (Fin m)` and `lexOrder`).
* `branchAtoms_eq`: the encoded atoms of the branch law of `orderedRound` at a realized graph,
  `bind (asHistory (mixBranches b u) _) (fun w => start (applyDraw S B (G, w)))`, are
  `branchAtoms m Δ (capOf B Δ) (stateWord S) (graphWord G) b' u'`, where `b'` and `u'` are the two
  branch laws with encoded samples: weights `q / 2 * 1` and successor state words, in atom order.
-/

namespace KMeansRuntime.Branch
open KMeansPhysicalCopies KMeansRuntime.StateWord KMeansRuntime.Layout
open KMeansRounding

/-! ## Lists of bits -/

section Lists

theorem zipWith_ofFn {α β γ : Type*} {k : ℕ} (f : α → β → γ) (g : Fin k → α) (h : Fin k → β) :
    List.zipWith f (List.ofFn g) (List.ofFn h) = List.ofFn fun i => f (g i) (h i) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_zipWith, List.getElem_ofFn]

theorem zip_ofFn {α β : Type*} {k : ℕ} (g : Fin k → α) (h : Fin k → β) :
    (List.ofFn g).zip (List.ofFn h) = List.ofFn fun i => (g i, h i) := by
  rw [List.zip_eq_zipWith, zipWith_ofFn]

theorem range_eq_ofFn (k : ℕ) : List.range k = List.ofFn fun i : Fin k => (i : ℕ) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_range, List.getElem_ofFn]

theorem length_filter_self (l : List Bool) :
    (l.filter fun b => b).length = (l.map fun b => if b = true then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [List.filter_cons, ih]
    omega

theorem countRow_ofFn {k : ℕ} (g : Fin k → Bool) :
    countRow (List.ofFn g) = ∑ i, if g i = true then 1 else 0 := by
  rw [countRow, length_filter_self, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]

theorem any_ofFn {α : Type*} {k : ℕ} (g : Fin k → α) (p : α → Bool) :
    (List.ofFn g).any p = decide (∃ i, p (g i) = true) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true]
  constructor
  · rintro ⟨b, hb, hpb⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨i, hpb⟩
  · rintro ⟨i, hi⟩
    exact ⟨g i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩

theorem all_ofFn {α : Type*} {k : ℕ} (g : Fin k → α) (p : α → Bool) :
    (List.ofFn g).all p = decide (∀ i, p (g i) = true) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  constructor
  · intro h i
    exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact h i

theorem anyRow_ofFn {k : ℕ} (g : Fin k → Bool) :
    anyRow (List.ofFn g) = decide (∃ i, g i = true) :=
  any_ofFn g fun b => b

theorem foldl_orRow {k : ℕ} (z : Fin k → Bool) (Fs : List (Fin k → Bool)) :
    (Fs.map List.ofFn).foldl orRow (List.ofFn z) =
      List.ofFn fun i => z i || Fs.any fun F => F i := by
  induction Fs generalizing z with
  | nil => simp
  | cons F Fs ih =>
    rw [List.map_cons, List.foldl_cons,
      show orRow (List.ofFn z) (List.ofFn F) = List.ofFn (fun i => z i || F i) from
        zipWith_ofFn _ _ _, ih]
    simp only [List.any_cons, Bool.or_assoc]

theorem chunksAux_flatten {L : ℕ} (hL : 0 < L) : ∀ (rows : List (List Bool)) (fuel : ℕ),
    (∀ r ∈ rows, r.length = L) → rows.length ≤ fuel → chunksAux L fuel rows.flatten = rows
  | [], fuel, _, _ => by cases fuel <;> rfl
  | r :: rs, fuel, hr, hf => by
    have hrl : r.length = L := hr r List.mem_cons_self
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have IH := chunksAux_flatten hL rs fuel (fun x hx => hr x (List.mem_cons_of_mem _ hx))
      (by simp at hf; omega)
    cases r with
    | nil => simp at hrl; omega
    | cons b r' =>
      show (b :: (r' ++ rs.flatten)).take L :: chunksAux L fuel ((b :: (r' ++ rs.flatten)).drop L) =
        (b :: r') :: rs
      rw [← List.cons_append, List.take_left' hrl, List.drop_left' hrl, IH]

theorem length_le_flatten {L : ℕ} (hL : 0 < L) (rows : List (List Bool))
    (h : ∀ r ∈ rows, r.length = L) : rows.length ≤ rows.flatten.length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have h1 := h r List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- Cutting the concatenation of rows of length `L` into blocks of `L` bits gives the rows back
(also when there are no rows). -/
theorem chunks_flatten {L : ℕ} (rows : List (List Bool)) (h : ∀ r ∈ rows, r.length = L)
    (hne : 0 < L ∨ rows = []) : chunks L rows.flatten = rows := by
  rcases hne with hL | rfl
  · exact chunksAux_flatten hL rows _ h (length_le_flatten hL rows h)
  · rfl

theorem flatMap_single {α β : Type*} (g : α → β) (L : List α) :
    L.flatMap (fun x => [g x]) = L.map g := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.map_cons, ih, List.singleton_append]

end Lists

/-! ## Rows over the copies -/

section Copies
variable {m Δ : ℕ}

/-- The copy at the flat index `k = f * Δ + j`. -/
def cp (k : Fin (m * Δ)) : Fin m × Fin Δ := finProdFinEquiv.symm k

theorem cp_mk (f : Fin m) (j : Fin Δ) (h : (f:ℕ) * Δ + j < m * Δ) :
    cp (⟨(f:ℕ) * Δ + j, h⟩ : Fin (m * Δ)) = (f, j) := by
  show finProdFinEquiv.symm _ = _
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [finProdFinEquiv_apply_val]
  show (f:ℕ) * Δ + j = (j:ℕ) + Δ * f
  ring

theorem cp_symm (x : Fin m × Fin Δ) : cp (finProdFinEquiv x) = x :=
  Equiv.symm_apply_apply _ _

theorem cp_inj {k k' : Fin (m * Δ)} : cp k = cp k' ↔ k = k' :=
  finProdFinEquiv.symm.injective.eq_iff

theorem forall_cp {p : Fin m × Fin Δ → Prop} : (∀ k : Fin (m * Δ), p (cp k)) ↔ ∀ x, p x :=
  ⟨fun h x => by simpa only [cp_symm] using h (finProdFinEquiv x), fun h _ => h _⟩

theorem exists_cp {p : Fin m × Fin Δ → Prop} : (∃ k : Fin (m * Δ), p (cp k)) ↔ ∃ x, p x :=
  ⟨fun ⟨_, hk⟩ => ⟨_, hk⟩, fun ⟨x, hx⟩ => ⟨finProdFinEquiv x, by simpa only [cp_symm] using hx⟩⟩

/-- The row of a predicate on the copies, in layout order. -/
def crow (P : Fin m × Fin Δ → Bool) : List Bool := List.ofFn fun k : Fin (m * Δ) => P (cp k)

theorem length_crow (P : Fin m × Fin Δ → Bool) : (crow P).length = m * Δ := List.length_ofFn

theorem crow_congr {P Q : Fin m × Fin Δ → Bool} (h : ∀ x, P x = true ↔ Q x = true) :
    crow P = crow Q :=
  congrArg crow (funext fun x => Bool.eq_iff_iff.mpr (h x))

theorem crow_nil (hN : m * Δ = 0) (P : Fin m × Fin Δ → Bool) : crow P = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_crow, hN])

theorem flatten_ofFn_ofFn {α : Type*} (g : Fin m → Fin Δ → α) :
    (List.ofFn fun f => List.ofFn fun j => g f j).flatten =
      List.ofFn fun k : Fin (m * Δ) => g (cp k).1 (cp k).2 := by
  rw [List.ofFn_mul (fun k : Fin (m * Δ) => g (cp k).1 (cp k).2)]
  simp only [cp_mk]

theorem flatten_ofFn_flatten {α : Type*} (X : Fin m → Fin Δ → List α) :
    (List.ofFn fun f => (List.ofFn fun j => X f j).flatten).flatten =
      (List.ofFn fun k : Fin (m * Δ) => X (cp k).1 (cp k).2).flatten := by
  have h1 : (List.ofFn fun f => (List.ofFn fun j => X f j).flatten) =
      (List.ofFn fun f => List.ofFn fun j => X f j).map List.flatten := by
    rw [List.map_ofFn]
    rfl
  rw [h1, ← List.flatten_flatten, flatten_ofFn_ofFn]

theorem rowLayout_eq_crow (P : Fin m × Fin Δ → Bool) :
    rowLayout m Δ (fun f j => P (f, j)) = crow P := by
  rw [rowLayout, flatten_ofFn_ofFn]
  rfl

theorem andRow_crow (P Q : Fin m × Fin Δ → Bool) :
    andRow (crow P) (crow Q) = crow fun x => P x && Q x :=
  zipWith_ofFn _ _ _

theorem orRow_crow (P Q : Fin m × Fin Δ → Bool) :
    orRow (crow P) (crow Q) = crow fun x => P x || Q x :=
  zipWith_ofFn _ _ _

theorem notRow_crow (P : Fin m × Fin Δ → Bool) : notRow (crow P) = crow fun x => !P x := by
  simp only [notRow, crow, List.map_ofFn, Function.comp_def]

theorem maskRow_crow (s : Bool) (P : Fin m × Fin Δ → Bool) :
    maskRow s (crow P) = crow fun x => s && P x := by
  simp only [maskRow, crow, List.map_ofFn, Function.comp_def]

theorem countRow_crow (P : Fin m × Fin Δ → Bool) :
    countRow (crow P) = (Finset.univ.filter fun x => P x = true).card := by
  rw [crow, countRow_ofFn, Finset.card_filter]
  exact Equiv.sum_comp finProdFinEquiv.symm (fun x => if P x = true then 1 else 0)

theorem anyRow_crow (P : Fin m × Fin Δ → Bool) : anyRow (crow P) = decide (∃ x, P x = true) := by
  rw [crow, anyRow_ofFn]
  exact decide_eq_decide.mpr (exists_cp (p := fun x => P x = true))

theorem replicate_crow :
    List.replicate (m * Δ) false = crow fun _ : Fin m × Fin Δ => false := by
  apply List.ext_getElem
  · simp [length_crow]
  · intro i _ _
    simp [crow]

/-- The disjunction of rows of copies. -/
theorem orRows_crow (z : Fin m × Fin Δ → Bool) {K : ℕ} (F : Fin K → Fin m × Fin Δ → Bool) :
    orRows (crow z) (List.ofFn fun k => crow (F k)) =
      crow fun x => z x || decide (∃ k, F k x = true) := by
  have h : (List.ofFn fun k => crow (F k)) =
      (List.ofFn fun k => fun t : Fin (m * Δ) => F k (cp t)).map List.ofFn := by
    rw [List.map_ofFn]
    rfl
  rw [orRows, h]
  unfold crow
  rw [foldl_orRow]
  congr 1
  funext t
  rw [any_ofFn]

/-- The reset labels: a label is set when one of its copies is. -/
theorem spread_crow (P : Fin m × Fin Δ → Bool) :
    spread Δ (crow P) = crow fun x : Fin m × Fin Δ => decide (∃ j, P (x.1, j) = true) := by
  rcases Nat.eq_zero_or_pos Δ with hΔ | hΔ
  · subst hΔ
    rw [crow_nil (Nat.mul_zero m), crow_nil (Nat.mul_zero m)]
    rfl
  · have h1 : crow P = (List.ofFn fun f : Fin m => List.ofFn fun j : Fin Δ => P (f, j)).flatten := by
      rw [flatten_ofFn_ofFn]
      rfl
    have h2 : (crow fun x : Fin m × Fin Δ => decide (∃ j, P (x.1, j) = true)) =
        (List.ofFn fun f : Fin m => List.ofFn fun _ : Fin Δ =>
          decide (∃ j, P (f, j) = true)).flatten := by
      rw [flatten_ofFn_ofFn]
      rfl
    have hlen : ∀ r ∈ (List.ofFn fun f : Fin m => List.ofFn fun j : Fin Δ => P (f, j)),
        r.length = Δ := by
      intro r hr
      obtain ⟨f, rfl⟩ := List.mem_ofFn.mp hr
      exact List.length_ofFn
    rw [h1, h2, spread, chunks_flatten _ hlen (Or.inl hΔ), List.map_ofFn]
    congr 2
    funext f
    simp only [Function.comp_apply, List.map_ofFn, anyRow_ofFn, Function.comp_def]

end Copies

/-! ## The state word in rows -/

section State
variable {m n Δ : ℕ}

/-- The word with active copies `V` and old copies `O c` of every client `c`. -/
def wordOf (V : Finset (Fin m × Fin Δ)) (O : Fin n → Finset (Fin m × Fin Δ)) : List Bool :=
  crow (fun x => decide (x ∈ V)) ++ (List.ofFn fun c => crow fun x => decide (x ∈ O c)).flatten

theorem stateWord_eq_wordOf (u : State (Fin m) (Fin n) Δ) :
    stateWord u = wordOf u.active u.old := by
  rw [stateWord_eq_layout, stateLayout, List.ofFn_succ, List.flatten_cons, wordOf]
  congr 1
  · exact (rowLayout_eq_crow (fun x => stateBit u 0 x)).trans
      (crow_congr fun x => by simp [stateBit])
  · congr 2
    funext c
    exact (rowLayout_eq_crow (fun x => stateBit u c.succ x)).trans
      (crow_congr fun x => by simp [stateBit])

theorem take_stateWord (u : State (Fin m) (Fin n) Δ) :
    (stateWord u).take (m * Δ) = crow fun x => decide (x ∈ u.active) := by
  rw [stateWord_eq_wordOf, wordOf, List.take_left' (length_crow _)]

theorem drop_stateWord (u : State (Fin m) (Fin n) Δ) :
    (stateWord u).drop (m * Δ) =
      (List.ofFn fun c => crow fun x => decide (x ∈ u.old c)).flatten := by
  rw [stateWord_eq_wordOf, wordOf, List.drop_left' (length_crow _)]

theorem wordOf_nil (hN : m * Δ = 0) (V : Finset (Fin m × Fin Δ))
    (O : Fin n → Finset (Fin m × Fin Δ)) : wordOf V O = [] := by
  rw [wordOf, crow_nil hN, List.nil_append, List.flatten_eq_nil_iff]
  intro r hr
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hr
  exact crow_nil hN _

theorem card_filter_mem (s : Finset (Fin m × Fin Δ)) :
    (Finset.univ.filter fun x => decide (x ∈ s) = true).card = s.card := by
  congr 1
  ext x
  simp

/-- **`refill`, `keep` and the fallback on the rows of the state word.** With the erased copies `E`
as a row and reset sites `R` read from the spread row of `Sw`, `succCore` writes the word of the
state with active copies `refill S.active E R` and old copies `keep (S.old c) E R` when at least
`Δ` copies stay active, and the word of `S` otherwise. -/
theorem succCore_eq (S : State (Fin m) (Fin n) Δ) (E : Finset (Fin m × Fin Δ))
    (R : Finset (Fin m)) (Sw : List Bool)
    (hS : spread Δ Sw = crow fun x : Fin m × Fin Δ => decide (x.1 ∈ R)) :
    succCore (m * Δ) Δ (stateWord S) (crow fun x => decide (x ∈ E)) Sw =
      if Δ ≤ (refill S.active E R).card then
        wordOf (refill S.active E R) (fun c => keep (S.old c) E R) else stateWord S := by
  rcases Nat.eq_zero_or_pos (m * Δ) with hN | hN
  · have hw : stateWord S = [] :=
      List.eq_nil_of_length_eq_zero (by rw [stateWord_length, hN, Nat.mul_zero])
    rw [hw, wordOf_nil hN, hN]
    simp [succCore, andRow, orRow, countRow, chunks, chunksAux]
  · have hV : orRow (andRow (crow fun x => decide (x ∈ S.active))
        (notRow (crow fun x => decide (x ∈ E)))) (crow fun x : Fin m × Fin Δ => decide (x.1 ∈ R)) =
        crow fun x => decide (x ∈ refill S.active E R) := by
      rw [notRow_crow, andRow_crow, orRow_crow]
      apply crow_congr
      intro x
      simp only [refill, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
        Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨x.1, h, rfl⟩
      · rintro (h | ⟨a, ha, hx⟩)
        · exact Or.inl h
        · exact Or.inr (hx ▸ ha)
    have hcount : countRow (crow fun x => decide (x ∈ refill S.active E R)) =
        (refill S.active E R).card := by
      rw [countRow_crow, card_filter_mem]
    have hmap : (List.ofFn fun c => crow fun x => decide (x ∈ S.old c)).map
        (fun o => andRow o (andRow (notRow (crow fun x => decide (x ∈ E)))
          (notRow (crow fun x : Fin m × Fin Δ => decide (x.1 ∈ R))))) =
        List.ofFn fun c => crow fun x => decide (x ∈ keep (S.old c) E R) := by
      rw [List.map_ofFn]
      congr 1
      funext c
      simp only [Function.comp_apply]
      rw [notRow_crow, notRow_crow, andRow_crow, andRow_crow]
      apply crow_congr
      intro x
      simp [keep]
      tauto
    have hrows : chunks (m * Δ) (List.ofFn fun c => crow fun x => decide (x ∈ S.old c)).flatten =
        List.ofFn fun c => crow fun x => decide (x ∈ S.old c) := by
      apply chunks_flatten _ _ (Or.inl hN)
      intro r hr
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hr
      exact length_crow _
    simp only [succCore]
    rw [take_stateWord, drop_stateWord, hS, hV, hcount, hrows, hmap]
    rfl

end State

/-! ## Encodings of the graph and of the samples -/

section Encodings
variable {m Δ : ℕ}

/-- The graph word: the row of every source copy `h` lists the bits of `(i, h) ∈ G`. -/
def graphWord (G : Graph (Fin m) Δ) : List Bool :=
  graphLayout m Δ fun f j f' j' => decide (((f', j'), (f, j)) ∈ G)

/-- The word of a balanced sample. -/
def balWord (raw : Finset (Copy (Fin m) Δ)) : List Bool :=
  rowLayout m Δ fun f j => decide ((f, j) ∈ raw)

/-- The word of an unbalanced sample. -/
def actWord (raw : Finset (Action (Fin m) Δ)) : List Bool :=
  actionLayout m Δ (fun f j => decide (((f, j), none) ∈ raw))
    (fun f j f' j' => decide (((f, j), some (f', j')) ∈ raw))

/-- The tagged word of a sample: `false` for the balanced branch, `true` for the unbalanced. -/
def sampleWord : Sample (Fin m) Δ → List Bool
  | .inl raw => false :: balWord raw
  | .inr raw => true :: actWord raw

theorem graphRows (G : Graph (Fin m) Δ) :
    chunks (m * Δ) (graphWord G) =
      List.ofFn fun k : Fin (m * Δ) => crow fun i => decide ((i, cp k) ∈ G) := by
  have h : graphWord G =
      (List.ofFn fun k : Fin (m * Δ) => crow fun i => decide ((i, cp k) ∈ G)).flatten := by
    rw [graphWord, graphLayout, flatten_ofFn_flatten]
    congr 2
    funext k
    exact rowLayout_eq_crow (fun i => decide ((i, cp k) ∈ G))
  rw [h]
  apply chunks_flatten
  · intro r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    exact length_crow _
  · rcases Nat.eq_zero_or_pos (m * Δ) with hN | hN
    · exact Or.inr (List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn, hN]))
    · exact Or.inl hN

theorem balWord_eq (raw : Finset (Copy (Fin m) Δ)) :
    balWord raw = crow fun x => decide (x ∈ raw) :=
  rowLayout_eq_crow (fun x => decide (x ∈ raw))

theorem actBlocks (raw : Finset (Action (Fin m) Δ)) :
    chunks (m * Δ + 1) (actWord raw) =
      List.ofFn fun k : Fin (m * Δ) =>
        decide ((cp k, none) ∈ raw) :: crow fun i => decide ((cp k, some i) ∈ raw) := by
  have h : actWord raw = (List.ofFn fun k : Fin (m * Δ) =>
      decide ((cp k, none) ∈ raw) :: crow fun i => decide ((cp k, some i) ∈ raw)).flatten := by
    rw [actWord, actionLayout, flatten_ofFn_flatten]
    congr 2
    funext k
    exact congrArg₂ List.cons rfl (rowLayout_eq_crow (fun i => decide ((cp k, some i) ∈ raw)))
  rw [h]
  apply chunks_flatten _ _ (Or.inl (Nat.succ_pos _))
  intro r hr
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
  rw [List.length_cons, length_crow]

/-- The threshold as the integer of the comparisons `B * Δ < r`. -/
def capOf (B : ℚ) (Δ : ℕ) : ℕ := (⌊B * Δ⌋ + 1).toNat

theorem capOf_spec (B : ℚ) (Δ : ℕ) (r : ℕ) : B * (Δ : ℚ) < r ↔ capOf B Δ ≤ r := by
  rw [capOf, Int.toNat_le, Int.add_one_le_iff, Int.floor_lt]
  norm_cast

end Encodings

/-! ## The sources of a realized graph, bit by bit -/

section Rows
variable {m Δ : ℕ}

theorem balRow_crow (a : Fin m × Fin Δ → Bool) (rec : Fin m × Fin Δ → Fin m × Fin Δ → Bool) :
    balRow Δ (crow a) (List.ofFn fun k : Fin (m * Δ) => crow (rec (cp k))) =
      crow fun h => a h && decide ((Finset.univ.filter fun i => rec h i = true).card = Δ) := by
  rw [balRow, crow, zipWith_ofFn]
  simp only [countRow_crow]
  rfl

theorem bigRow_crow (cap : ℕ) (a : Fin m × Fin Δ → Bool)
    (rec : Fin m × Fin Δ → Fin m × Fin Δ → Bool) :
    bigRow cap (crow a) (List.ofFn fun k : Fin (m * Δ) => crow (rec (cp k))) =
      crow fun h => a h && decide (cap ≤ (Finset.univ.filter fun i => rec h i = true).card) := by
  rw [bigRow, crow, zipWith_ofFn]
  simp only [countRow_crow]
  rfl

theorem bool_conflict (c e r : Bool) :
    ((!(c && !e) || !r) = true) ↔ (c = true → e = false → r = false) := by
  cases c <;> cases e <;> cases r <;> simp

/-- The selection of the balanced branch, bit by bit. -/
theorem selBal_crow (cand : Fin m × Fin Δ → Bool) (rec : Fin m × Fin Δ → Fin m × Fin Δ → Bool) :
    selBal (crow cand) (List.ofFn fun k : Fin (m * Δ) => crow (rec (cp k))) =
      crow fun h => cand h && decide (∀ h', cand h' = true → h' ≠ h →
        ∀ i, ¬(rec h i = true ∧ rec h' i = true)) := by
  have hitems : (List.range (List.ofFn fun k : Fin (m * Δ) => crow (rec (cp k))).length).zip
      ((crow cand).zip (List.ofFn fun k : Fin (m * Δ) => crow (rec (cp k)))) =
      List.ofFn fun k : Fin (m * Δ) => ((k : ℕ), cand (cp k), crow (rec (cp k))) := by
    rw [List.length_ofFn, range_eq_ofFn, crow, zip_ofFn, zip_ofFn]
  simp only [selBal, hitems]
  rw [List.map_ofFn, crow]
  congr 1
  funext k
  simp only [Function.comp_apply, conflictFree, all_ofFn]
  congr 1
  apply decide_eq_decide.mpr
  refine Iff.trans ?_ (forall_cp (p := fun h' => cand h' = true → h' ≠ cp k →
    ∀ i, ¬(rec (cp k) i = true ∧ rec h' i = true)))
  apply forall_congr'
  intro k'
  have hk : ((k' : ℕ) = (k : ℕ)) ↔ cp k' = cp k := by rw [cp_inj, Fin.val_inj]
  rw [bool_conflict, andRow_crow, anyRow_crow]
  simp only [decide_eq_false_iff_not, hk, Bool.and_eq_true, not_exists, ne_eq]

theorem erasedBal_crow (sel : Fin m × Fin Δ → Bool)
    (rec : Fin m × Fin Δ → Fin m × Fin Δ → Bool) :
    erasedBal (m * Δ) (crow sel) (List.ofFn fun k : Fin (m * Δ) => crow (rec (cp k))) =
      crow fun i => decide (∃ h, sel h = true ∧ rec h i = true) := by
  have h : List.zipWith maskRow (crow sel) (List.ofFn fun k : Fin (m * Δ) => crow (rec (cp k))) =
      List.ofFn fun k : Fin (m * Δ) => crow fun i => sel (cp k) && rec (cp k) i := by
    rw [crow, zipWith_ofFn]
    congr 1
    funext k
    exact maskRow_crow _ _
  rw [erasedBal, h, replicate_crow, orRows_crow]
  apply crow_congr
  intro i
  simp only [Bool.false_or, decide_eq_true_eq, Bool.and_eq_true]
  exact exists_cp (p := fun h => sel h = true ∧ rec h i = true)

theorem unbalFire_crow (a bal big : Fin m × Fin Δ → Bool)
    (rec : Fin m × Fin Δ → Fin m × Fin Δ → Bool) (nb : Fin m × Fin Δ → Bool)
    (sb : Fin m × Fin Δ → Fin m × Fin Δ → Bool) :
    unbalFire (crow a) (crow bal) (crow big) (List.ofFn fun k : Fin (m * Δ) => crow (rec (cp k)))
      (List.ofFn fun k : Fin (m * Δ) => nb (cp k) :: crow (sb (cp k))) =
      List.ofFn fun k : Fin (m * Δ) => crow fun i => rec (cp k) i &&
        (a (cp k) && !bal (cp k) && ((big (cp k) && sb (cp k) i) || (!big (cp k) && nb (cp k)))) := by
  simp only [unbalFire, crow, zip_ofFn, zipWith_ofFn, fireRow, firstBit, List.tail_cons,
    List.map_ofFn, Function.comp_def, andRow]

theorem unbalSites_crow (a bal big nb : Fin m × Fin Δ → Bool)
    (sb : Fin m × Fin Δ → Fin m × Fin Δ → Bool) :
    unbalSites (crow a) (crow bal) (crow big)
      (List.ofFn fun k : Fin (m * Δ) => nb (cp k) :: crow (sb (cp k))) =
      crow fun h => big h || (a h && !bal h && nb h) := by
  simp only [unbalSites, crow, zip_ofFn, zipWith_ofFn, firstBit]

end Rows

/-! ## The sets of the round actions, by membership -/

section Sets
variable {m Δ : ℕ}

theorem mem_outgoing (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ) (h i : Copy (Fin m) Δ) :
    i ∈ outgoing A G h ↔ i ∈ A ∧ (i, h) ∈ G := by
  simp [outgoing]

theorem mem_balanceSelect (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ)
    (raw : Finset (Copy (Fin m) Δ)) (h : Copy (Fin m) Δ) :
    h ∈ balanceSelect A G raw ↔ (h ∈ raw ∧ h ∈ balanced A G) ∧
      ∀ h', (h' ∈ raw ∧ h' ∈ balanced A G) → h' ≠ h →
        ∀ i, ¬(i ∈ outgoing A G h ∧ i ∈ outgoing A G h') := by
  simp only [balanceSelect, Finset.mem_filter]
  simp only [clean, conflicts, Finset.mem_filter, Finset.disjoint_left, Finset.mem_erase]
  constructor
  · rintro ⟨hb, hr, hd⟩
    refine ⟨⟨hr, hb⟩, ?_⟩
    rintro h' ⟨hr', hb'⟩ hne i ⟨hi, hi'⟩
    exact hd hr' ⟨⟨hne, hb'⟩, fun hdis => hdis hi hi'⟩
  · rintro ⟨⟨hr, hb⟩, H⟩
    refine ⟨hb, hr, ?_⟩
    rintro h' hr' ⟨⟨hne, hb'⟩, hnd⟩
    apply hnd
    intro i hi hi'
    exact H h' ⟨hr', hb'⟩ hne i ⟨hi, hi'⟩

theorem mem_unbalanced_none (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ) (B : ℚ)
    (h : Copy (Fin m) Δ) :
    (h, none) ∈ unbalanced A G B ↔ h ∈ A ∧ h ∉ balanced A G ∧ h ∉ heavy A G B := by
  simp only [unbalanced, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨h', ⟨hA, hb⟩, hmem⟩
    by_cases hh : h' ∈ heavy A G B
    · rw [if_pos hh] at hmem
      simp only [Finset.mem_image] at hmem
      obtain ⟨j, _, he⟩ := hmem
      simp at he
    · rw [if_neg hh, Finset.mem_singleton] at hmem
      simp only [Prod.mk.injEq, and_true] at hmem
      subst hmem
      exact ⟨hA, hb, hh⟩
  · rintro ⟨hA, hb, hh⟩
    refine ⟨h, ⟨hA, hb⟩, ?_⟩
    rw [if_neg hh, Finset.mem_singleton]

theorem mem_unbalanced_some (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ) (B : ℚ)
    (h i : Copy (Fin m) Δ) :
    (h, some i) ∈ unbalanced A G B ↔
      h ∈ A ∧ h ∉ balanced A G ∧ h ∈ heavy A G B ∧ i ∈ outgoing A G h := by
  simp only [unbalanced, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨h', ⟨hA, hb⟩, hmem⟩
    by_cases hh : h' ∈ heavy A G B
    · rw [if_pos hh] at hmem
      simp only [Finset.mem_image] at hmem
      obtain ⟨j, hj, he⟩ := hmem
      simp only [Prod.mk.injEq, Option.some.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hA, hb, hh, hj⟩
    · rw [if_neg hh, Finset.mem_singleton] at hmem
      simp at hmem
  · rintro ⟨hA, hb, hh, hi⟩
    refine ⟨h, ⟨hA, hb⟩, ?_⟩
    rw [if_pos hh]
    simp only [Finset.mem_image]
    exact ⟨i, hi, rfl⟩

theorem mem_eraseUnbalanced (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ) (B : ℚ)
    (raw : Finset (Action (Fin m) Δ)) (i : Copy (Fin m) Δ) :
    i ∈ eraseUnbalanced A G B raw ↔ ∃ h, i ∈ outgoing A G h ∧ (h ∈ A ∧ h ∉ balanced A G) ∧
      ((h ∈ heavy A G B ∧ (h, some i) ∈ raw) ∨ (h ∉ heavy A G B ∧ (h, none) ∈ raw)) := by
  simp only [eraseUnbalanced, Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨⟨h, o⟩, ⟨hraw, hun⟩, hi⟩
    cases o with
    | none =>
      rw [mem_unbalanced_none] at hun
      exact ⟨h, hi, ⟨hun.1, hun.2.1⟩, Or.inr ⟨hun.2.2, hraw⟩⟩
    | some j =>
      rw [mem_unbalanced_some] at hun
      simp only [chunk, Finset.mem_inter, Finset.mem_singleton] at hi
      obtain ⟨hi1, rfl⟩ := hi
      exact ⟨h, hi1, ⟨hun.1, hun.2.1⟩, Or.inl ⟨hun.2.2.1, hraw⟩⟩
  · rintro ⟨h, hi, ⟨hA, hb⟩, (⟨hh, hr⟩ | ⟨hh, hr⟩)⟩
    · refine ⟨(h, some i), ⟨hr, (mem_unbalanced_some A G B h i).mpr ⟨hA, hb, hh, hi⟩⟩, ?_⟩
      simp only [chunk, Finset.mem_inter, Finset.mem_singleton, and_true]
      exact hi
    · refine ⟨(h, none), ⟨hr, (mem_unbalanced_none A G B h).mpr ⟨hA, hb, hh⟩⟩, ?_⟩
      simp only [chunk]
      exact hi

theorem mem_resetUnbalanced (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ) (B : ℚ)
    (raw : Finset (Action (Fin m) Δ)) (f : Fin m) :
    f ∈ resetUnbalanced A G B raw ↔ ∃ j, (f, j) ∈ heavy A G B ∨
      (((f, j) ∈ A ∧ (f, j) ∉ balanced A G) ∧ ((f, j), none) ∈ raw) := by
  simp only [resetUnbalanced, Finset.mem_union, Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro (⟨h, hh, rfl⟩ | ⟨⟨h, o⟩, ⟨hr, hu⟩, rfl⟩)
    · exact ⟨h.2, Or.inl hh⟩
    · cases o with
      | none =>
        rw [mem_unbalanced_none] at hu
        exact ⟨h.2, Or.inr ⟨⟨hu.1, hu.2.1⟩, hr⟩⟩
      | some i =>
        rw [mem_unbalanced_some] at hu
        exact ⟨h.2, Or.inl hu.2.2.1⟩
  · rintro ⟨j, hh | ⟨⟨hA, hb⟩, hr⟩⟩
    · exact Or.inl ⟨(f, j), hh, rfl⟩
    · by_cases hh : (f, j) ∈ heavy A G B
      · exact Or.inl ⟨(f, j), hh, rfl⟩
      · exact Or.inr ⟨((f, j), none), ⟨hr, (mem_unbalanced_none A G B (f, j)).mpr ⟨hA, hb, hh⟩⟩, rfl⟩

end Sets

/-! ## The rows of one executed branch -/

section Branch
variable {m n Δ : ℕ}

theorem recRows_graph (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ) :
    recRows (crow fun x => decide (x ∈ A)) (chunks (m * Δ) (graphWord G)) =
      List.ofFn fun k : Fin (m * Δ) => crow fun i => decide (i ∈ outgoing A G (cp k)) := by
  rw [graphRows, recRows, List.map_ofFn]
  congr 1
  funext k
  simp only [Function.comp_apply]
  rw [andRow_crow]
  apply crow_congr
  intro i
  simp [mem_outgoing]

theorem balRow_graph (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ) :
    balRow Δ (crow fun x => decide (x ∈ A))
        (List.ofFn fun k : Fin (m * Δ) => crow fun i => decide (i ∈ outgoing A G (cp k))) =
      crow fun h => decide (h ∈ balanced A G) := by
  rw [balRow_crow _ (fun h i => decide (i ∈ outgoing A G h))]
  apply crow_congr
  intro h
  simp [balanced, card_filter_mem]

theorem bigRow_graph {B : ℚ} {cap : ℕ} (hcap : ∀ r : ℕ, B * (Δ : ℚ) < r ↔ cap ≤ r)
    (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ) :
    bigRow cap (crow fun x => decide (x ∈ A))
        (List.ofFn fun k : Fin (m * Δ) => crow fun i => decide (i ∈ outgoing A G (cp k))) =
      crow fun h => decide (h ∈ heavy A G B) := by
  rw [bigRow_crow _ _ (fun h i => decide (i ∈ outgoing A G h))]
  apply crow_congr
  intro h
  simp [heavy, card_filter_mem, hcap]

theorem selBal_graph (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ)
    (raw : Finset (Copy (Fin m) Δ)) :
    selBal (andRow (crow fun x => decide (x ∈ raw)) (crow fun h => decide (h ∈ balanced A G)))
        (List.ofFn fun k : Fin (m * Δ) => crow fun i => decide (i ∈ outgoing A G (cp k))) =
      crow fun h => decide (h ∈ balanceSelect A G raw) := by
  rw [andRow_crow, selBal_crow _ (fun h i => decide (i ∈ outgoing A G h))]
  apply crow_congr
  intro h
  rw [decide_eq_true_iff (p := h ∈ balanceSelect A G raw), mem_balanceSelect]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem erasedBal_graph (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ)
    (raw : Finset (Copy (Fin m) Δ)) :
    erasedBal (m * Δ) (crow fun h => decide (h ∈ balanceSelect A G raw))
        (List.ofFn fun k : Fin (m * Δ) => crow fun i => decide (i ∈ outgoing A G (cp k))) =
      crow fun i => decide (i ∈ eraseBalanced A G raw) := by
  rw [erasedBal_crow _ (fun h i => decide (i ∈ outgoing A G h))]
  apply crow_congr
  intro i
  simp [eraseBalanced]

theorem unbalFire_graph (A : Finset (Copy (Fin m) Δ)) (G : Graph (Fin m) Δ) (B : ℚ)
    (raw : Finset (Action (Fin m) Δ)) :
    orRows (List.replicate (m * Δ) false)
      (unbalFire (crow fun x => decide (x ∈ A)) (crow fun h => decide (h ∈ balanced A G))
        (crow fun h => decide (h ∈ heavy A G B))
        (List.ofFn fun k : Fin (m * Δ) => crow fun i => decide (i ∈ outgoing A G (cp k)))
        (List.ofFn fun k : Fin (m * Δ) =>
          decide ((cp k, none) ∈ raw) :: crow fun i => decide ((cp k, some i) ∈ raw))) =
      crow fun i => decide (i ∈ eraseUnbalanced A G B raw) := by
  rw [unbalFire_crow _ _ _ (fun h i => decide (i ∈ outgoing A G h)) (fun h => decide ((h, none) ∈ raw))
    (fun h i => decide ((h, some i) ∈ raw)), replicate_crow, orRows_crow]
  apply crow_congr
  intro i
  rw [decide_eq_true_iff (p := i ∈ eraseUnbalanced A G B raw), mem_eraseUnbalanced,
    ← exists_cp (p := fun h => i ∈ outgoing A G h ∧ (h ∈ A ∧ h ∉ balanced A G) ∧
      ((h ∈ heavy A G B ∧ (h, some i) ∈ raw) ∨ (h ∉ heavy A G B ∧ (h, none) ∈ raw)))]
  simp only [Bool.false_or, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]

/-- The successor word of a balanced sample, with the erased copies and the reset row read off. -/
theorem succBal_eq (S : State (Fin m) (Fin n) Δ) (B : ℚ) (G : Graph (Fin m) Δ)
    (raw : Finset (Copy (Fin m) Δ)) :
    succBal m Δ (capOf B Δ) (stateWord S) (graphWord G) (balWord raw) =
      succCore (m * Δ) Δ (stateWord S)
        (crow fun i => decide (i ∈ eraseBalanced S.active G raw))
        (crow fun h => decide (h ∈ heavy S.active G B) ||
          decide (h ∈ balanceSelect S.active G raw)) := by
  simp only [succBal]
  rw [take_stateWord, recRows_graph, balRow_graph, bigRow_graph (capOf_spec B Δ), balWord_eq,
    selBal_graph, erasedBal_graph, orRow_crow]

/-- The successor word of an unbalanced sample, with the erased copies and the reset row read
off. -/
theorem succUnbal_eq (S : State (Fin m) (Fin n) Δ) (B : ℚ) (G : Graph (Fin m) Δ)
    (raw : Finset (Action (Fin m) Δ)) :
    succUnbal m Δ (capOf B Δ) (stateWord S) (graphWord G) (actWord raw) =
      succCore (m * Δ) Δ (stateWord S)
        (crow fun i => decide (i ∈ eraseUnbalanced S.active G B raw))
        (crow fun h => decide (h ∈ heavy S.active G B) ||
          (decide (h ∈ S.active) && !decide (h ∈ balanced S.active G) &&
            decide ((h, none) ∈ raw))) := by
  simp only [succUnbal]
  rw [take_stateWord, recRows_graph, balRow_graph, bigRow_graph (capOf_spec B Δ), actBlocks,
    unbalFire_graph, unbalSites_crow _ _ _ (fun h => decide ((h, none) ∈ raw))
      (fun h i => decide ((h, some i) ∈ raw))]

theorem stateWord_applyDraw_cases [LinearOrder (Copy (Fin m) Δ)]
    (S : State (Fin m) (Fin n) Δ) (B : ℚ) (G : Graph (Fin m) Δ) (w : Sample (Fin m) Δ) :
    stateWord (applyDraw S B (G, w)) =
      if Δ ≤ (refill S.active (erasedAt S.active G B w) (resetAt S.active G B w)).card then
        wordOf (refill S.active (erasedAt S.active G B w) (resetAt S.active G B w))
          (fun c => keep (S.old c) (erasedAt S.active G B w) (resetAt S.active G B w))
      else stateWord S := by
  simp only [applyDraw, effects_eq]
  by_cases h : Δ ≤ (refill S.active (erasedAt S.active G B w) (resetAt S.active G B w)).card
  · rw [dif_pos h, if_pos h]
    exact stateWord_eq_wordOf _
  · rw [dif_neg h, if_neg h]

theorem stateWord_applyDraw_inl_def [LinearOrder (Copy (Fin m) Δ)]
    (S : State (Fin m) (Fin n) Δ) (B : ℚ) (G : Graph (Fin m) Δ) (raw : Finset (Copy (Fin m) Δ)) :
    stateWord (applyDraw S B (G, .inl raw)) =
      succBal m Δ (capOf B Δ) (stateWord S) (graphWord G) (balWord raw) := by
  rw [stateWord_applyDraw_cases, succBal_eq]
  refine (succCore_eq S (erasedAt S.active G B (.inl raw)) (resetAt S.active G B (.inl raw)) _
    ?_).symm
  rw [spread_crow]
  apply crow_congr
  intro x
  show _ ↔ decide (x.1 ∈ resetBalanced S.active G B raw) = true
  simp only [decide_eq_true_eq, Bool.or_eq_true, resetBalanced, Finset.mem_image,
    Finset.mem_union]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(x.1, j), hj, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y.2, by rw [← hyx]; exact hy⟩

theorem stateWord_applyDraw_inr_def [LinearOrder (Copy (Fin m) Δ)]
    (S : State (Fin m) (Fin n) Δ) (B : ℚ) (G : Graph (Fin m) Δ)
    (raw : Finset (Action (Fin m) Δ)) :
    stateWord (applyDraw S B (G, .inr raw)) =
      succUnbal m Δ (capOf B Δ) (stateWord S) (graphWord G) (actWord raw) := by
  rw [stateWord_applyDraw_cases, succUnbal_eq]
  refine (succCore_eq S (erasedAt S.active G B (.inr raw)) (resetAt S.active G B (.inr raw)) _
    ?_).symm
  rw [spread_crow]
  apply crow_congr
  intro x
  show _ ↔ decide (x.1 ∈ resetUnbalanced S.active G B raw) = true
  rw [decide_eq_true_iff (p := x.1 ∈ resetUnbalanced S.active G B raw), mem_resetUnbalanced]
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]

/-- `stateWord_applyDraw` on the balanced branch, for any instances. -/
theorem stateWord_applyDraw_inl [instF : DecidableEq (Fin m)] [LinearOrder (Copy (Fin m) Δ)]
    (S : State (Fin m) (Fin n) Δ) (B : ℚ) (G : Graph (Fin m) Δ) (raw : Finset (Copy (Fin m) Δ)) :
    stateWord (applyDraw S B (G, .inl raw)) =
      succBal m Δ (capOf B Δ) (stateWord S) (graphWord G) (balWord raw) := by
  obtain rfl : instF = instDecidableEqFin m := Subsingleton.elim _ _
  exact stateWord_applyDraw_inl_def S B G raw

/-- `stateWord_applyDraw` on the unbalanced branch, for any instances. -/
theorem stateWord_applyDraw_inr [instF : DecidableEq (Fin m)] [LinearOrder (Copy (Fin m) Δ)]
    (S : State (Fin m) (Fin n) Δ) (B : ℚ) (G : Graph (Fin m) Δ)
    (raw : Finset (Action (Fin m) Δ)) :
    stateWord (applyDraw S B (G, .inr raw)) =
      succUnbal m Δ (capOf B Δ) (stateWord S) (graphWord G) (actWord raw) := by
  obtain rfl : instF = instDecidableEqFin m := Subsingleton.elim _ _
  exact stateWord_applyDraw_inr_def S B G raw

/-- **The successor state word of one executed draw.** For every state `S`, threshold `B`, realized
graph `G` and sample `w` of either branch, the word of `applyDraw S B (G, w)` is computed by the
same-source word function `succWord` from the word of `S`, the graph word, the integer threshold
`capOf B Δ` and the sample word. No hypothesis; the fallback of `applyDraw` (fewer than `Δ`
copies would stay active) is the `else` branch of `succCore`. -/
theorem stateWord_applyDraw [DecidableEq (Fin m)] [LinearOrder (Copy (Fin m) Δ)]
    (S : State (Fin m) (Fin n) Δ) (B : ℚ) (G : Graph (Fin m) Δ) (w : Sample (Fin m) Δ) :
    stateWord (applyDraw S B (G, w)) =
      succWord m Δ (capOf B Δ) (stateWord S) (graphWord G) (sampleWord w) := by
  cases w with
  | inl raw => exact stateWord_applyDraw_inl S B G raw
  | inr raw => exact stateWord_applyDraw_inr S B G raw

end Branch

/-! ## The atoms of the branch law -/

section Atoms
variable {m n Δ : ℕ}

theorem bind_start_atoms {X Y : Type*} (L : KMeansSupport.Law X) (hv : KMeansSupport.IsLaw L)
    (f : X → Y) :
    (KMeansHistory.bind (asHistory L hv) fun w => KMeansHistory.start (f w)).atoms =
      L.map fun x => (x.1 * 1, f x.2) := by
  show L.flatMap (fun x => [(x.1 * 1, f x.2)]) = _
  exact flatMap_single _ L

/-- **The encoded atoms of the branch law of `orderedRound` at a realized graph `G` and threshold
`B`.** Written as in `orderedRound`: `bind (asHistory (mixBranches b u) _)` with the
deterministic continuation `start (applyDraw S B (G, w))`. Its atoms with state words are the
same-source `branchAtoms` of the encoded branch laws: the balanced atoms first, then the
unbalanced atoms, each with weight `q / 2 * 1` and successor word `succBal`/`succUnbal`. -/
theorem branchAtoms_eq [DecidableEq (Fin m)] [LinearOrder (Copy (Fin m) Δ)]
    (S : State (Fin m) (Fin n) Δ) (B : ℚ) (G : Graph (Fin m) Δ)
    (b : KMeansSupport.Law (Finset (Copy (Fin m) Δ)))
    (u : KMeansSupport.Law (Finset (Action (Fin m) Δ)))
    (hv : KMeansSupport.IsLaw (mixBranches b u)) :
    (KMeansHistory.bind (asHistory (mixBranches b u) hv)
        fun w => KMeansHistory.start (applyDraw S B (G, w))).atoms.map
        (fun a => (a.1, stateWord a.2)) =
      branchAtoms m Δ (capOf B Δ) (stateWord S) (graphWord G)
        (b.map fun p => (p.1, balWord p.2)) (u.map fun p => (p.1, actWord p.2)) := by
  rw [bind_start_atoms]
  simp only [mixBranches, branchAtoms, List.map_append, List.map_map, Function.comp_def,
    stateWord_applyDraw_inl, stateWord_applyDraw_inr]

end Atoms

end KMeansRuntime.Branch

#print axioms KMeansRuntime.Branch.stateWord_applyDraw
#print axioms KMeansRuntime.Branch.stateWord_applyDraw_inl
#print axioms KMeansRuntime.Branch.stateWord_applyDraw_inr
#print axioms KMeansRuntime.Branch.succCore_eq
#print axioms KMeansRuntime.Branch.succBal_eq
#print axioms KMeansRuntime.Branch.succUnbal_eq
#print axioms KMeansRuntime.Branch.branchAtoms_eq
#print axioms KMeansRuntime.Branch.capOf_spec
#print axioms KMeansRuntime.Branch.graphWord
#print axioms KMeansRuntime.Branch.sampleWord
#print axioms KMeansRuntime.Branch.capOf
