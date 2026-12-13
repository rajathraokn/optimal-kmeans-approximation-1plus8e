import ClaudeStateWord
import ClaudeStateLayout

/-!
# State words in the same-source layout

Project Lean 4.20.1. `ClaudeStateLayout` is compiled from the same source on this toolchain and on
OpenAI's pinned Lean 4.34.1, where machines read and write state words through it. This file
identifies the project's state word `stateWord` (`ClaudeStateWord`) with that layout.

* `stateWord_eq_layout`: `stateWord u` is `stateLayout n m Δ` of the bits `stateBit u i (f, j)`.
* `stateWord_getElem`: the bit of row `i`, label `f` and copy `j` sits at `copyIndex m Δ i f j`.
* `activeRow_stateWord`, `oldRow_stateWord`: the rows cut out by `activeRow` and `oldRow` are the
  membership rows of the active copies and of the old copies of a client.
* `rowLayout_length`: every row has `m * Δ` bits.
-/

namespace KMeansRuntime.StateWord
open KMeansPhysicalCopies

theorem rowLayout_length {m Δ : ℕ} (bit : Fin m → Fin Δ → Bool) :
    (Layout.rowLayout m Δ bit).length = m * Δ := by
  simp [Layout.rowLayout, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]

theorem block_lt {m Δ : ℕ} (f : Fin m) (j : Fin Δ) : (f:ℕ) * Δ + j < m * Δ := by
  have h1 : ((f:ℕ) + 1) * Δ ≤ m * Δ := Nat.mul_le_mul_right Δ f.isLt
  have h2 : ((f:ℕ) + 1) * Δ = f * Δ + Δ := Nat.succ_mul _ _
  have := j.isLt
  omega

/-- The position `i * (m * Δ) + (f * Δ + j)` decodes, through `finProdFinEquiv` twice, to row `i`,
label `f` and copy `j`. -/
theorem decode_copyIndex {m n Δ : ℕ} (i : Fin (n + 1)) (f : Fin m) (j : Fin Δ)
    (h : (i:ℕ) * (m * Δ) + (f * Δ + j) < (n + 1) * (m * Δ)) :
    (finProdFinEquiv.symm (⟨(i:ℕ) * (m * Δ) + (f * Δ + j), h⟩ : Fin ((n + 1) * (m * Δ)))).1 = i ∧
      finProdFinEquiv.symm
        (finProdFinEquiv.symm (⟨(i:ℕ) * (m * Δ) + (f * Δ + j), h⟩ : Fin ((n + 1) * (m * Δ)))).2 =
        (f, j) := by
  have hfj := block_lt f j
  have hj := j.isLt
  have e1 : ((i:ℕ) * (m * Δ) + (f * Δ + j)) / (m * Δ) = i := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]; omega
  have hx : ((i:ℕ) * (m * Δ) + (f * Δ + j)) % (m * Δ) = f * Δ + j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfj]
  have e2 : ((i:ℕ) * (m * Δ) + (f * Δ + j)) % (m * Δ) / Δ = f := by
    rw [hx]
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]; omega
  have e3 : ((i:ℕ) * (m * Δ) + (f * Δ + j)) % (m * Δ) % Δ = j := by
    rw [hx, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
  exact ⟨Fin.ext e1, Prod.ext (Fin.ext e2) (Fin.ext e3)⟩

/-- **The state word is the same-source layout of its bits.** -/
theorem stateWord_eq_layout {m n Δ : ℕ} (u : State (Fin m) (Fin n) Δ) :
    stateWord u = Layout.stateLayout n m Δ (fun i f j => stateBit u i (f, j)) := by
  rw [stateWord, List.ofFn_mul]
  unfold Layout.stateLayout Layout.rowLayout
  congr 1
  congr 1
  funext i
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext f
  congr 1
  funext j
  obtain ⟨d1, d2⟩ := decode_copyIndex i f j (by
    have := block_lt f j
    have h1 : ((i:ℕ) + 1) * (m * Δ) ≤ (n + 1) * (m * Δ) := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at h1
    omega)
  simp only [d1, d2]

/-- The bit of row `i`, label `f` and copy `j` of a state word sits at `copyIndex m Δ i f j`. -/
theorem stateWord_getElem {m n Δ : ℕ} (u : State (Fin m) (Fin n) Δ) (i : Fin (n + 1)) (f : Fin m)
    (j : Fin Δ) (h : Layout.copyIndex m Δ i f j < (stateWord u).length) :
    (stateWord u)[Layout.copyIndex m Δ i f j] = stateBit u i (f, j) := by
  have h' : (i:ℕ) * (m * Δ) + (f * Δ + j) < (n + 1) * (m * Δ) := by
    rw [stateWord_length] at h
    exact h
  obtain ⟨d1, d2⟩ := decode_copyIndex i f j h'
  simp only [stateWord, Layout.copyIndex, List.getElem_ofFn]
  rw [d1, d2]

/-- In a flatten of rows of length `k`, row `i` is cut out by dropping `i * k` bits and taking
`k`. -/
theorem flatten_row {α : Type*} {k : ℕ} :
    ∀ (L : List (List α)) (i : ℕ), (∀ r ∈ L, r.length = k) → (hi : i < L.length) →
      (L.flatten.drop (i * k)).take k = L[i] := by
  intro L
  induction L with
  | nil => intro i _ hi; simp at hi
  | cons r rs ih =>
    intro i hk hi
    have hr : r.length = k := hk r (by simp)
    cases i with
    | zero => simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.take_left' hr,
        List.getElem_cons_zero]
    | succ i =>
      rw [List.flatten_cons, Nat.succ_mul, Nat.add_comm (i * k) k, ← List.drop_drop,
        List.drop_left' hr]
      exact ih i (fun x hx => hk x (List.mem_cons_of_mem _ hx)) (by simpa using hi)

theorem stateLayout_row {n m Δ : ℕ} (bit : Fin (n + 1) → Fin m → Fin Δ → Bool) (i : Fin (n + 1)) :
    ((Layout.stateLayout n m Δ bit).drop (i * (m * Δ))).take (m * Δ) =
      Layout.rowLayout m Δ (bit i) := by
  have hk : ∀ r ∈ List.ofFn (fun i => Layout.rowLayout m Δ (bit i)), r.length = m * Δ := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hr
    rw [List.getElem_ofFn]
    exact rowLayout_length _
  unfold Layout.stateLayout
  rw [flatten_row _ i hk (by simpa using i.isLt), List.getElem_ofFn]

/-- The active row of a state word is the membership row of the active copies. -/
theorem activeRow_stateWord {m n Δ : ℕ} (u : State (Fin m) (Fin n) Δ) :
    Layout.activeRow m Δ (stateWord u) =
      Layout.rowLayout m Δ (fun f j => decide ((f, j) ∈ u.active)) := by
  have h := stateLayout_row (fun i f j => stateBit u i (f, j)) 0
  simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero] at h
  rw [Layout.activeRow, stateWord_eq_layout, h]
  rfl

/-- The old row of client `c` of a state word is the membership row of its old copies. -/
theorem oldRow_stateWord {m n Δ : ℕ} (u : State (Fin m) (Fin n) Δ) (c : Fin n) :
    Layout.oldRow m Δ c (stateWord u) =
      Layout.rowLayout m Δ (fun f j => decide ((f, j) ∈ u.old c)) := by
  have h := stateLayout_row (fun i f j => stateBit u i (f, j)) c.succ
  simp only [Fin.val_succ] at h
  rw [Layout.oldRow, stateWord_eq_layout, h]
  rfl

#print axioms rowLayout_length
#print axioms stateWord_eq_layout
#print axioms stateWord_getElem
#print axioms stateLayout_row
#print axioms activeRow_stateWord
#print axioms oldRow_stateWord

end KMeansRuntime.StateWord
