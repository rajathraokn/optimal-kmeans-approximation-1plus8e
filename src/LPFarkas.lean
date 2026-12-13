import LPIndices

/-! Farkas' lemma over ℚ by Fourier–Motzkin elimination.

This module proves the inequality form of the theorem of the alternative
for every finite rational system `a z ≤ b`, without any external linear
programming library.  It is an existence statement only: no algorithm or
running time is claimed here. -/
namespace KMeansLP
open Matrix
open scoped BigOperators

universe u

/-- Either `a z ≤ b` is feasible, or a nonnegative combination of the rows
vanishes while the same combination of the right-hand sides is negative. -/
def Alternative {R C : Type*} [Fintype R] [Fintype C] (a : Matrix R C ℚ) (b : R → ℚ) : Prop :=
  (∃ z, a *ᵥ z ≤ b) ∨ (∃ w, 0 ≤ w ∧ a.transpose *ᵥ w = 0 ∧ b ⬝ᵥ w < 0)

theorem exists_between_finsets (L U : Finset ℚ) (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ x : ℚ, (∀ l ∈ L, l ≤ x) ∧ (∀ u ∈ U, x ≤ u) := by
  by_cases hL : L.Nonempty
  · exact ⟨L.max' hL, fun l hl => L.le_max' l hl, fun u hu => h _ (L.max'_mem hL) u hu⟩
  · by_cases hU : U.Nonempty
    · exact ⟨U.min' hU, fun l hl => (hL ⟨l, hl⟩).elim, fun u hu => U.min'_le u hu⟩
    · exact ⟨0, fun l hl => (hL ⟨l, hl⟩).elim, fun u hu => (hU ⟨u, hu⟩).elim⟩

section Elimination
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The Fourier–Motzkin row combinations eliminating a variable whose
coefficients are `c`: keep the rows with zero coefficient and add every
positive/negative pair with positive multipliers. -/
def elim (c : ι → ℚ) : Matrix (ι ⊕ (ι × ι)) ι ℚ
  | .inl i, r => if c i = 0 ∧ r = i then 1 else 0
  | .inr (p, q), r =>
      if 0 < c p ∧ c q < 0 then (if r = p then -c q else 0) + (if r = q then c p else 0) else 0

omit [Fintype ι] in
theorem elim_nonneg (c : ι → ℚ) (x : ι ⊕ (ι × ι)) (r : ι) : 0 ≤ elim c x r := by
  rcases x with i | ⟨p, q⟩
  · simp only [elim]; split <;> norm_num
  · simp only [elim]
    split
    · rename_i h
      have hp : 0 ≤ -c q := by linarith [h.2]
      have hq : 0 ≤ c p := h.1.le
      apply add_nonneg
      · split <;> simp [hp]
      · split <;> simp [hq]
    · exact le_rfl

theorem elim_inl (c v : ι → ℚ) (i : ι) :
    (elim c *ᵥ v) (.inl i) = if c i = 0 then v i else 0 := by
  simp only [mulVec, dotProduct, elim]
  by_cases h : c i = 0
  · simp [h]
  · simp [h]

theorem elim_inr (c v : ι → ℚ) (p q : ι) :
    (elim c *ᵥ v) (.inr (p, q)) =
      if 0 < c p ∧ c q < 0 then -c q * v p + c p * v q else 0 := by
  simp only [mulVec, dotProduct, elim]
  split
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  · simp

theorem elim_kills (c : ι → ℚ) : elim c *ᵥ c = 0 := by
  funext x
  rcases x with i | ⟨p, q⟩
  · rw [elim_inl]; split <;> simp_all
  · rw [elim_inr]; split
    · simp only [Pi.zero_apply]; ring
    · rfl

end Elimination

/-- Coefficients of the first variable. -/
def head {ι : Type*} {n : ℕ} (a : Matrix ι (Fin (n+1)) ℚ) : ι → ℚ := fun i => a i 0

/-- The remaining columns. -/
def rest {ι : Type*} {n : ℕ} (a : Matrix ι (Fin (n+1)) ℚ) : Matrix ι (Fin n) ℚ :=
  fun r j => a r j.succ

/-- The coefficient column of the eliminated variable and the remaining columns. -/
theorem mulVec_cons {ι : Type*} [Fintype ι] {n : ℕ} (a : Matrix ι (Fin (n+1)) ℚ) (x : ℚ)
    (z : Fin n → ℚ) (i : ι) :
    (a *ᵥ (Fin.cons x z : Fin (n+1) → ℚ)) i = a i 0 * x + ((rest a) *ᵥ z) i := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, rest]

/-- A feasible point of the eliminated system extends to the original one. -/
theorem lift_feasible {ι : Type u} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : Matrix ι (Fin (n+1)) ℚ) (b : ι → ℚ) (z : Fin n → ℚ)
    (hz : (elim (head a) * (rest a)) *ᵥ z ≤ elim (head a) *ᵥ b) :
    ∃ x : ℚ, a *ᵥ (Fin.cons x z : Fin (n+1) → ℚ) ≤ b := by
  let c : ι → ℚ := head a
  let a' : Matrix ι (Fin n) ℚ := rest a
  let s : ι → ℚ := fun i => b i - (a' *ᵥ z) i
  have red : elim c *ᵥ (a' *ᵥ z) ≤ elim c *ᵥ b := by
    rw [mulVec_mulVec]; exact hz
  have zero (i : ι) (hi : c i = 0) : 0 ≤ s i := by
    have h := red (.inl i)
    rw [elim_inl, elim_inl, if_pos hi, if_pos hi] at h
    dsimp [s]; linarith
  have pair (p q : ι) (hp : 0 < c p) (hq : c q < 0) : 0 ≤ -c q * s p + c p * s q := by
    have h := red (.inr (p, q))
    rw [elim_inr, elim_inr, if_pos ⟨hp, hq⟩, if_pos ⟨hp, hq⟩] at h
    dsimp [s]; linarith
  let L := (Finset.univ.filter fun q => c q < 0).image fun q => s q / c q
  let U := (Finset.univ.filter fun p => 0 < c p).image fun p => s p / c p
  obtain ⟨x, lo, hi⟩ := exists_between_finsets L U (by
    intro l hl u hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have hq' : c q < 0 := (Finset.mem_filter.mp hq).2
    have hp' : 0 < c p := (Finset.mem_filter.mp hp).2
    have key := pair p q hp' hq'
    have eq1 : s p = (s p / c p) * c p := (div_mul_cancel₀ _ hp'.ne').symm
    have eq2 : s q = (s q / c q) * c q := (div_mul_cancel₀ _ hq'.ne).symm
    have neg : c p * c q < 0 := mul_neg_of_pos_of_neg hp' hq'
    rw [eq1, eq2] at key
    nlinarith)
  refine ⟨x, fun i => ?_⟩
  rw [mulVec_cons]
  change c i * x + (a' *ᵥ z) i ≤ b i
  have hs : (a' *ᵥ z) i = b i - s i := by dsimp [s]; ring
  rw [hs]
  rcases lt_trichotomy (c i) 0 with neg | eq | pos
  · have h := lo (s i / c i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg⟩, rfl⟩)
    have h' := (div_le_iff_of_neg neg).mp h
    linarith
  · rw [eq]; linarith [zero i eq]
  · have h := hi (s i / c i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos⟩, rfl⟩)
    have h' := (le_div_iff₀ pos).mp h
    linarith

/-- A certificate for the eliminated system pulls back to the original one. -/
theorem lift_certificate {ι : Type u} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : Matrix ι (Fin (n+1)) ℚ) (b : ι → ℚ) (w : ι ⊕ (ι × ι) → ℚ) (hw : 0 ≤ w)
    (ker : (elim (head a) * (rest a)).transpose *ᵥ w = 0)
    (neg : (elim (head a) *ᵥ b) ⬝ᵥ w < 0) :
    ∃ v, 0 ≤ v ∧ a.transpose *ᵥ v = 0 ∧ b ⬝ᵥ v < 0 := by
  let M := elim (head a)
  refine ⟨M.transpose *ᵥ w, ?_, ?_, ?_⟩
  · intro i
    simp only [Pi.zero_apply, mulVec, dotProduct, transpose_apply]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (elim_nonneg _ x i) (hw x)
  · rw [mulVec_mulVec, ← transpose_mul]
    funext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · have col : ∀ x, (M * a) x 0 = (M *ᵥ (head a)) x := fun x => by
        simp [M, Matrix.mul_apply, mulVec, dotProduct, head]
      have kill : ∀ x, (M *ᵥ (head a)) x = 0 := fun x => congrFun (elim_kills (head a)) x
      simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at col kill ⊢
      simp only [col, kill, zero_mul, Finset.sum_const_zero]
    · have col : ∀ x, (M * a) x j'.succ = (M * (rest a)) x j' := fun x => by
        simp [Matrix.mul_apply, rest]
      have h := congrFun ker j'
      simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at h ⊢
      simp only [col]
      exact h
  · rw [dotProduct_mulVec, vecMul_transpose]
    exact neg

/-- Farkas' lemma for `Fin n` columns, by induction on the number of variables. -/
theorem farkas_fin : ∀ (n : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a : Matrix ι (Fin n) ℚ) (b : ι → ℚ), Alternative a b
  | 0, ι, _, _, a, b => by
    by_cases h : ∀ i, 0 ≤ b i
    · left
      refine ⟨0, fun i => ?_⟩
      simpa [mulVec, dotProduct] using h i
    · right
      push_neg at h
      obtain ⟨i, hi⟩ := h
      refine ⟨Pi.single i 1, ?_, ?_, ?_⟩
      · intro r
        by_cases e : r = i
        · subst e; simp
        · simp [Pi.single_apply, e]
      · funext j; exact j.elim0
      · simpa [dotProduct, Pi.single_apply] using hi
  | n+1, ι, _, _, a, b => by
    rcases farkas_fin n (elim (head a) * (rest a))
        (elim (head a) *ᵥ b) with ⟨z, hz⟩ | ⟨w, hw, ker, neg⟩
    · left
      obtain ⟨x, hx⟩ := lift_feasible a b z hz
      exact ⟨_, hx⟩
    · right
      exact lift_certificate a b w hw ker neg

/-- Farkas' lemma for an arbitrary finite column type. -/
theorem farkas {R C : Type*} [Fintype R] [Fintype C] (a : Matrix R C ℚ) (b : R → ℚ) :
    Alternative a b := by
  classical
  let e := Fintype.equivFin C
  rcases farkas_fin (Fintype.card C) (a.submatrix id e.symm) b with ⟨z, hz⟩ | ⟨w, hw, ker, neg⟩
  · left
    refine ⟨z ∘ e, fun i => ?_⟩
    have eq : (a *ᵥ (z ∘ e)) i = (a.submatrix id e.symm *ᵥ z) i := by
      simp only [mulVec, dotProduct, submatrix_apply, id, Function.comp_apply]
      calc ∑ k, a i k * z (e k) = ∑ k, (fun j => a i (e.symm j) * z j) (e k) := by simp
        _ = ∑ j, a i (e.symm j) * z j := e.sum_comp (fun j => a i (e.symm j) * z j)
    rw [eq]; exact hz i
  · right
    refine ⟨w, hw, ?_, neg⟩
    funext k
    have h := congrFun ker (e k)
    simpa [mulVec, dotProduct, submatrix_apply, transpose_apply] using h

#print axioms farkas
end KMeansLP
