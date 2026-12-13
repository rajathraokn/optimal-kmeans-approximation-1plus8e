import ClaudeStateLayoutBridge
import ClaudeThresholdSource

/-!
# The threshold cap of an executed round, from the state word and the graph word

Project Lean 4.20.1. `ClaudeThresholdSource` is compiled from the same source on this toolchain
and on OpenAI's pinned Lean 4.34.1, where the machine of `ClaudeThresholdMachine` computes its
function `capWord`. This file proves that `capWord`, read on the active row of the project's state
word (`ClaudeStateWord`) and on the graph word of `ClaudeBranchSource`, is the threshold cap of
`orderedRound` (`formal-physical/OrderedRound.lean`): for the threshold `B = pivotThreshold b A G`
of the program, `B * Δ < r ↔ capWord Δ p q a gw ≤ r` for every natural `r`.

* `pivotThreshold_mul`: `pivotThreshold b A G * Δ = max Δ (b * D)` with the natural deficit
  `D = ∑ h ∈ A, (Δ - c_h)`, `c_h = (A.filter fun i => (i, h) ∈ G).card`.
* `deficit_stateWord`, `capWord_eq`: `capWord` on the active row of `stateWord x` and on the graph
  word of `G` is `thresholdCap Δ p q D` for the deficit `D` of `x.active` in `G`.
* `thresholdCap_spec`: `max Δ (p / q * D) < r ↔ thresholdCap Δ p q D ≤ r` for `0 < q`.
* `capWord_spec` (**first theorem**): for every state `x`, graph `G`, naturals `p`, `q` with
  `0 < q` and natural `r`, `pivotThreshold (p / q) x.active G * Δ < r ↔ capWord Δ p q
  (activeRow m Δ (stateWord x)) (graphLayout m Δ fun f j f' j' => decide (((f', j'), (f, j)) ∈ G))
  ≤ r`.
* `capWord_spec_rat`: the same for a rational `b ≥ 0` with `p = b.num.toNat` and `q = b.den`.
* `threshold_pos`: the program's constant `A.plan.schedule.threshold A.plan.error` is positive;
  `program_capWord_spec`: the cap of the program's threshold.
* `capWord_eq_floor`, `program_capWord_eq_floor`: `capWord … = (⌊pivotThreshold b x.active G * Δ⌋
  + 1).toNat`, the integer `capOf (pivotThreshold b x.active G) Δ` of the branch track.
* `pivotThreshold_congr_inst`: `pivotThreshold` does not depend on the decidability instance.
-/

namespace KMeansRuntime.Threshold
open KMeansPhysicalCopies KMeansRuntime.StateWord KMeansRuntime.Layout KMeansRuntime.Branch

/-! ## Lists of bits -/

section Lists

private theorem zipWith_ofFn' {α β γ : Type*} {k : ℕ} (f : α → β → γ) (g : Fin k → α)
    (h : Fin k → β) :
    List.zipWith f (List.ofFn g) (List.ofFn h) = List.ofFn fun i => f (g i) (h i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_zipWith, List.getElem_ofFn]

private theorem length_filter_true (l : List Bool) :
    (l.filter fun b => b).length = (l.map fun b => if b = true then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [List.filter_cons, ih]
    omega

private theorem countRow_ofFn' {k : ℕ} (g : Fin k → Bool) :
    countRow (List.ofFn g) = ∑ i, if g i = true then 1 else 0 := by
  rw [countRow, length_filter_true, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem chunksAux_flatten' {L : ℕ} (hL : 0 < L) : ∀ (rows : List (List Bool)) (fuel : ℕ),
    (∀ r ∈ rows, r.length = L) → rows.length ≤ fuel → chunksAux L fuel rows.flatten = rows
  | [], fuel, _, _ => by cases fuel <;> rfl
  | r :: rs, fuel, hr, hf => by
    have hrl : r.length = L := hr r (List.mem_cons_self ..)
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    cases r with
    | nil => simp at hrl; omega
    | cons b r' =>
      rw [List.flatten_cons, List.cons_append, chunksAux, ← List.cons_append, List.take_left' hrl,
        List.drop_left' hrl, chunksAux_flatten' hL rs fuel
          (fun x hx => hr x (List.mem_cons_of_mem _ hx)) (by simp at hf; omega)]

private theorem length_le_flatten' {L : ℕ} (hL : 0 < L) (rows : List (List Bool))
    (h : ∀ r ∈ rows, r.length = L) : rows.length ≤ rows.flatten.length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have h1 := h r (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- Cutting the concatenation of rows of `L` bits into blocks of `L` bits gives the rows back. -/
private theorem chunks_flatten' {L : ℕ} (rows : List (List Bool)) (h : ∀ r ∈ rows, r.length = L)
    (hne : 0 < L ∨ rows = []) : chunks L rows.flatten = rows := by
  rcases hne with hL | rfl
  · exact chunksAux_flatten' hL rows _ h (length_le_flatten' hL rows h)
  · rfl

/-- The deficit of an active row and of the recipient rows of a matrix of bits, as a sum over the
flat indices. -/
private theorem deficit_ofFn {N : ℕ} (Δ : ℕ) (α : Fin N → Bool) (ε : Fin N → Fin N → Bool) :
    deficit Δ (List.ofFn α) (recRows (List.ofFn α) (List.ofFn fun k => List.ofFn fun k' => ε k k')) =
      ∑ k, if α k = true then Δ - ∑ k', (if (α k' && ε k k') = true then 1 else 0) else 0 := by
  rw [deficit, recRows, List.map_ofFn, zipWith_ofFn', List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.comp_apply, andRow, zipWith_ofFn', countRow_ofFn']

end Lists

/-! ## Rows over the copies -/

section Copies
variable {m Δ : ℕ}

private theorem fpe_mk (f : Fin m) (j : Fin Δ) (h : (f:ℕ) * Δ + j < m * Δ) :
    finProdFinEquiv.symm (⟨(f:ℕ) * Δ + j, h⟩ : Fin (m * Δ)) = (f, j) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [finProdFinEquiv_apply_val]
  show (f:ℕ) * Δ + j = (j:ℕ) + Δ * f
  ring

private theorem flatten_ofFn_ofFn' {α : Type*} (g : Fin m → Fin Δ → α) :
    (List.ofFn fun f => List.ofFn fun j => g f j).flatten =
      List.ofFn fun k : Fin (m * Δ) => g (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rw [List.ofFn_mul (fun k : Fin (m * Δ) => g (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)]
  simp only [fpe_mk]

/-- A row of the layout, over the flat index `k = f * Δ + j`. -/
private theorem rowLayout_ofFn (bit : Fin m → Fin Δ → Bool) :
    rowLayout m Δ bit =
      List.ofFn fun k : Fin (m * Δ) => bit (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rw [rowLayout, flatten_ofFn_ofFn']

/-- The graph word is the concatenation of the rows of the source copies, over flat indices. -/
private theorem graphLayout_flatten (edge : Fin m → Fin Δ → Fin m → Fin Δ → Bool) :
    graphLayout m Δ edge = (List.ofFn fun k : Fin (m * Δ) =>
      List.ofFn fun k' : Fin (m * Δ) => edge (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
        (finProdFinEquiv.symm k').1 (finProdFinEquiv.symm k').2).flatten := by
  have h1 : (List.ofFn fun f => (List.ofFn fun j => rowLayout m Δ (edge f j)).flatten) =
      (List.ofFn fun f => List.ofFn fun j => rowLayout m Δ (edge f j)).map List.flatten := by
    rw [List.map_ofFn]
    rfl
  rw [graphLayout, h1, ← List.flatten_flatten, flatten_ofFn_ofFn']
  congr 1
  congr 1
  funext k
  exact rowLayout_ofFn _

/-- The rows of the graph word: the row of the source copy `h` lists, for every recipient copy `i`
in layout order, the bit of `(i, h) ∈ G`. -/
private theorem graphRows (edge : Fin m → Fin Δ → Fin m → Fin Δ → Bool) :
    chunks (m * Δ) (graphLayout m Δ edge) = List.ofFn fun k : Fin (m * Δ) =>
      List.ofFn fun k' : Fin (m * Δ) => edge (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
        (finProdFinEquiv.symm k').1 (finProdFinEquiv.symm k').2 := by
  rw [graphLayout_flatten]
  apply chunks_flatten'
  · intro r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    exact List.length_ofFn
  · rcases Nat.eq_zero_or_pos (m * Δ) with hN | hN
    · right
      exact List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn, hN])
    · left
      exact hN

/-- The number of active recipients of the source `h`, from the bits of the flat recipient row. -/
private theorem count_flat (A : Finset (Fin m × Fin Δ))
    (G : Finset ((Fin m × Fin Δ) × (Fin m × Fin Δ))) (h : Fin m × Fin Δ) :
    (∑ k' : Fin (m * Δ),
        if (decide (((finProdFinEquiv.symm k').1, (finProdFinEquiv.symm k').2) ∈ A) &&
          decide ((((finProdFinEquiv.symm k').1, (finProdFinEquiv.symm k').2), h) ∈ G)) = true
        then 1 else 0) =
      (A.filter fun i => (i, h) ∈ G).card := by
  simp only [Prod.mk.eta]
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun i => if (decide (i ∈ A) && decide ((i, h) ∈ G)) = true then 1 else 0), Finset.card_filter]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (Fintype.sum_ite_mem A _)
  by_cases h1 : i ∈ A <;> by_cases h2 : (i, h) ∈ G <;> simp [h1, h2]

end Copies

/-! ## The deficit of the state word and the graph word -/

/-- **The deficit, read from the words.** On the active row of the state word of `x` and the graph
word of `G`, `deficit` is the natural deficit `∑ h ∈ x.active, (Δ - c_h)` with
`c_h = (x.active.filter fun i => (i, h) ∈ G).card`. -/
theorem deficit_stateWord {m n Δ : ℕ} (x : State (Fin m) (Fin n) Δ) (G : Graph (Fin m) Δ) :
    deficit Δ (activeRow m Δ (stateWord x))
        (recRows (activeRow m Δ (stateWord x)) (chunks (activeRow m Δ (stateWord x)).length
          (graphLayout m Δ fun f j f' j' => decide (((f', j'), (f, j)) ∈ G)))) =
      ∑ h ∈ x.active, (Δ - (x.active.filter fun i => (i, h) ∈ G).card) := by
  rw [activeRow_stateWord, rowLayout_length, graphRows, rowLayout_ofFn, deficit_ofFn,
    ← Fintype.sum_ite_mem x.active, ← Equiv.sum_comp finProdFinEquiv.symm
      (fun h => if h ∈ x.active then Δ - (x.active.filter fun i => (i, h) ∈ G).card else 0)]
  apply Finset.sum_congr rfl
  intro k _
  rw [count_flat]
  by_cases hk : finProdFinEquiv.symm k ∈ x.active
  · rw [if_pos (by simpa using hk), if_pos hk]
  · rw [if_neg (by simpa using hk), if_neg hk]

/-- `capWord` on the active row of the state word of `x` and on the graph word of `G` is the cap
of the natural deficit of `x.active` in `G`. -/
theorem capWord_eq {m n Δ : ℕ} (x : State (Fin m) (Fin n) Δ) (G : Graph (Fin m) Δ) (p q : ℕ) :
    capWord Δ p q (activeRow m Δ (stateWord x))
        (graphLayout m Δ fun f j f' j' => decide (((f', j'), (f, j)) ∈ G)) =
      thresholdCap Δ p q (∑ h ∈ x.active, (Δ - (x.active.filter fun i => (i, h) ∈ G).card)) := by
  rw [capWord, deficit_stateWord]

/-! ## The threshold of `pivotThreshold` -/

/-- **The threshold times `Δ`.** `pivotThreshold b A G * Δ = max Δ (b * D)` with the natural
deficit `D = ∑ h ∈ A, (Δ - c_h)`, for every rational `b` (also for `Δ = 0`). -/
theorem pivotThreshold_mul {F : Type*} {Δ : ℕ} [DecidableEq (Copy F Δ × Copy F Δ)] (b : ℚ)
    (A : Finset (Copy F Δ)) (G : Graph F Δ) :
    pivotThreshold b A G * Δ =
      max (Δ : ℚ) (b * ((∑ h ∈ A, (Δ - (A.filter fun i => (i, h) ∈ G).card) : ℕ) : ℚ)) := by
  unfold pivotThreshold
  rcases Nat.eq_zero_or_pos Δ with hΔ | hΔ
  · subst hΔ
    simp
  · have hd : (0:ℚ) < Δ := by exact_mod_cast hΔ
    rw [max_mul_of_nonneg _ _ hd.le, one_mul, mul_assoc, Finset.sum_mul, Nat.cast_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro h _
    rw [max_mul_of_nonneg _ _ hd.le, zero_mul, sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
    rcases le_total (A.filter fun i => (i, h) ∈ G).card Δ with hc | hc
    · rw [Nat.cast_sub hc, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hc))]
    · rw [Nat.sub_eq_zero_of_le hc, Nat.cast_zero,
        max_eq_right (sub_nonpos.mpr (by exact_mod_cast hc))]

/-- `pivotThreshold` does not depend on the decidability instance of the edges. -/
theorem pivotThreshold_congr_inst {F : Type*} {Δ : ℕ} (i₁ i₂ : DecidableEq (Copy F Δ × Copy F Δ))
    (b : ℚ) (A : Finset (Copy F Δ)) (G : Graph F Δ) :
    @pivotThreshold F Δ i₁ b A G = @pivotThreshold F Δ i₂ b A G := by
  rw [Subsingleton.elim i₁ i₂]

/-- **The comparison of the cap.** For `0 < q`, `max Δ (p / q * D) < r ↔ thresholdCap Δ p q D ≤ r`. -/
theorem thresholdCap_spec (Δ p q D r : ℕ) (hq : 0 < q) :
    max (Δ : ℚ) ((p : ℚ) / q * D) < r ↔ thresholdCap Δ p q D ≤ r := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [thresholdCap, Nat.add_one_le_iff, max_lt_iff, max_lt_iff, Nat.div_lt_iff_lt_mul hq,
    div_mul_eq_mul_div, div_lt_iff₀ hq']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-! ## The cap of the threshold -/

/-- **The threshold cap of an executed round (first theorem).** For every state `x`, every graph
`G`, every threshold constant `p / q` with `0 < q` and every natural `r`, the threshold
`B = pivotThreshold (p / q) x.active G` of `orderedRound` satisfies `B * Δ < r` exactly when the
word function `capWord`, read on the active row of the state word of `x` and on the graph word of
`G`, is at most `r`. -/
theorem capWord_spec {m n Δ : ℕ} (x : State (Fin m) (Fin n) Δ) (G : Graph (Fin m) Δ) (p q : ℕ)
    (hq : 0 < q) (r : ℕ) :
    pivotThreshold ((p : ℚ) / q) x.active G * Δ < r ↔
      capWord Δ p q (activeRow m Δ (stateWord x))
        (graphLayout m Δ fun f j f' j' => decide (((f', j'), (f, j)) ∈ G)) ≤ r := by
  rw [pivotThreshold_mul, capWord_eq, thresholdCap_spec _ _ _ _ _ hq]

/-- A nonnegative rational is `b.num.toNat / b.den`. -/
theorem num_toNat_div_den {b : ℚ} (hb : 0 ≤ b) : ((b.num.toNat : ℕ) : ℚ) / (b.den : ℚ) = b := by
  have h : ((b.num.toNat : ℕ) : ℚ) = ((b.num : ℤ) : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hb)]
  rw [h]
  exact Rat.num_div_den b

/-- `capWord_spec` for a nonnegative rational threshold constant `b`, with `p = b.num.toNat` and
`q = b.den`. -/
theorem capWord_spec_rat {m n Δ : ℕ} (x : State (Fin m) (Fin n) Δ) (G : Graph (Fin m) Δ) (b : ℚ)
    (hb : 0 ≤ b) (r : ℕ) :
    pivotThreshold b x.active G * Δ < r ↔
      capWord Δ b.num.toNat b.den (activeRow m Δ (stateWord x))
        (graphLayout m Δ fun f j f' j' => decide (((f', j'), (f, j)) ∈ G)) ≤ r := by
  have h := capWord_spec x G b.num.toNat b.den (Nat.pos_of_ne_zero b.den_nz) r
  rwa [num_toNat_div_den hb] at h

/-- Two naturals with the same upper bounds are equal. -/
private theorem nat_eq_of_le_iff {a c : ℕ} (h : ∀ r : ℕ, a ≤ r ↔ c ≤ r) : a = c :=
  le_antisymm ((h c).mpr le_rfl) ((h a).mp le_rfl)

/-- The integer `(⌊X⌋ + 1).toNat` of the comparisons `X < r`. -/
theorem floor_toNat_spec (X : ℚ) (r : ℕ) : X < r ↔ (⌊X⌋ + 1).toNat ≤ r := by
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt]
  norm_cast

/-- `capWord` is the integer `(⌊B * Δ⌋ + 1).toNat` of the threshold `B = pivotThreshold b x.active G`
(the `capOf B Δ` of the branch track), for every nonnegative rational `b`. -/
theorem capWord_eq_floor {m n Δ : ℕ} (x : State (Fin m) (Fin n) Δ) (G : Graph (Fin m) Δ) (b : ℚ)
    (hb : 0 ≤ b) :
    capWord Δ b.num.toNat b.den (activeRow m Δ (stateWord x))
        (graphLayout m Δ fun f j f' j' => decide (((f', j'), (f, j)) ∈ G)) =
      (⌊pivotThreshold b x.active G * Δ⌋ + 1).toNat :=
  nat_eq_of_le_iff fun r => (capWord_spec_rat x G b hb r).symm.trans (floor_toNat_spec _ r)

/-! ## The constant of the program -/

/-- The threshold constant of the program, `b = A.plan.schedule.threshold A.plan.error`, is
positive. -/
theorem threshold_pos {ε : ℝ} (A : RandomAccuracy ε) :
    0 < A.plan.schedule.threshold A.plan.error := by
  unfold Schedule.threshold
  have h1 := A.plan.positive
  have h2 := A.plan.schedule.tick_pos
  have h3 := A.plan.schedule.boost_pos
  positivity

theorem threshold_nonneg {ε : ℝ} (A : RandomAccuracy ε) :
    0 ≤ A.plan.schedule.threshold A.plan.error :=
  (threshold_pos A).le

/-- **The cap of the program's threshold.** With `b = A.plan.schedule.threshold A.plan.error`,
`p = b.num.toNat` and `q = b.den`, for every state `x` and graph `G` with `Δ = 2 ^ A.plan.exponent`
copies per label, `pivotThreshold b x.active G * Δ < r ↔ capWord Δ p q (activeRow …) (graph word)
≤ r`. -/
theorem program_capWord_spec {ε : ℝ} (A : RandomAccuracy ε) {m n : ℕ}
    (x : State (Fin m) (Fin n) (2 ^ A.plan.exponent)) (G : Graph (Fin m) (2 ^ A.plan.exponent))
    (r : ℕ) :
    pivotThreshold (A.plan.schedule.threshold A.plan.error) x.active G *
        ((2 ^ A.plan.exponent : ℕ) : ℚ) < r ↔
      capWord (2 ^ A.plan.exponent) (A.plan.schedule.threshold A.plan.error).num.toNat
        (A.plan.schedule.threshold A.plan.error).den
        (activeRow m (2 ^ A.plan.exponent) (stateWord x))
        (graphLayout m (2 ^ A.plan.exponent) fun f j f' j' => decide (((f', j'), (f, j)) ∈ G)) ≤ r :=
  capWord_spec_rat x G _ (threshold_nonneg A) r

/-- `program_capWord_spec` as an equation with the integer `capOf B Δ = (⌊B * Δ⌋ + 1).toNat` of the
branch track. -/
theorem program_capWord_eq_floor {ε : ℝ} (A : RandomAccuracy ε) {m n : ℕ}
    (x : State (Fin m) (Fin n) (2 ^ A.plan.exponent)) (G : Graph (Fin m) (2 ^ A.plan.exponent)) :
    capWord (2 ^ A.plan.exponent) (A.plan.schedule.threshold A.plan.error).num.toNat
        (A.plan.schedule.threshold A.plan.error).den
        (activeRow m (2 ^ A.plan.exponent) (stateWord x))
        (graphLayout m (2 ^ A.plan.exponent) fun f j f' j' => decide (((f', j'), (f, j)) ∈ G)) =
      (⌊pivotThreshold (A.plan.schedule.threshold A.plan.error) x.active G *
        ((2 ^ A.plan.exponent : ℕ) : ℚ)⌋ + 1).toNat :=
  capWord_eq_floor x G _ (threshold_nonneg A)

#print axioms deficit_stateWord
#print axioms capWord_eq
#print axioms pivotThreshold_mul
#print axioms pivotThreshold_congr_inst
#print axioms thresholdCap_spec
#print axioms capWord_spec
#print axioms num_toNat_div_den
#print axioms capWord_spec_rat
#print axioms floor_toNat_spec
#print axioms capWord_eq_floor
#print axioms threshold_pos
#print axioms threshold_nonneg
#print axioms program_capWord_spec
#print axioms program_capWord_eq_floor

end KMeansRuntime.Threshold
