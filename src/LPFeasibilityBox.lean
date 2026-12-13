import LPFeasibilityMargin

namespace KMeansLP
open Matrix
open scoped BigOperators

private def signedCols {R C : Type*} (M : Matrix R C ℤ) : Matrix R (C ⊕ C) ℤ
  | i,.inl j => M i j
  | i,.inr j => -M i j

private theorem signed_row {R C : Type*} [Fintype C] (M : Matrix R C ℤ) (v : C ⊕ C → ℚ) (i : R) :
    ((signedCols M).map (Int.castRingHom ℚ) *ᵥ v) i =
      (M.map (Int.castRingHom ℚ) *ᵥ fun j => v (.inl j)-v (.inr j)) i := by
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,Matrix.map_apply,signedCols,Int.coe_castRingHom,
    Int.cast_neg,neg_mul,Finset.sum_neg_distrib,mul_sub,Finset.sum_sub_distrib,sub_eq_add_neg,mul_add,mul_neg,Finset.sum_add_distrib]

/-- Every feasible finite free-variable integer system has a rational
solution inside an explicit bounded box. -/
theorem small_free_solution {R C : Type*} [Fintype R] [Fintype C]
    (M : Matrix R C ℤ) (b : R → ℤ) (K : ℕ) (kp : 1 ≤ K)
    (ab : ∀ i j, |M i j| ≤ (K:ℤ)) (bb : ∀ i, |b i| ≤ (K:ℤ))
    (ok : ∃ x, M.map (Int.castRingHom ℚ) *ᵥ x ≤ fun i => (b i:ℚ)) :
    ∃ x, (M.map (Int.castRingHom ℚ) *ᵥ x ≤ fun i => (b i:ℚ)) ∧
      ∀ j, |x j| ≤ (certificateBound (Fintype.card R) K:ℚ) := by
  obtain ⟨x,rows⟩ := ok
  let v : C ⊕ C → ℚ := Sum.elim (fun j => max (x j) 0) (fun j => max (-x j) 0)
  have vn : 0 ≤ v := by rintro (j|j) <;> exact le_max_right _ _
  have sub : (fun j => v (.inl j)-v (.inr j)) = x := by
    funext j
    dsimp [v]
    cases le_total 0 (x j) with
    | inl h => simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    | inr h => simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  have feas : (signedCols M).map (Int.castRingHom ℚ) *ᵥ v ≤ fun i => (b i:ℚ) := by
    intro i
    rw [signed_row,sub]
    exact rows i
  have mag : ∀ i j, |signedCols M i j| ≤ (K:ℤ) := by
    rintro i (j|j)
    · exact ab i j
    · simpa only [signedCols,abs_neg] using ab i j
  obtain ⟨D,dp,_,w,wn,fe,nums⟩ := small_inequalities (signedCols M) b K kp mag bb v vn feas
  let H := certificateBound (Fintype.card R) K
  have bound (j) : w j ≤ (H:ℚ) := by
    obtain ⟨a,ma,eq⟩ := nums j
    calc w j ≤ D*w j := le_mul_of_one_le_left (wn j) (by exact_mod_cast dp)
         _ = _ := eq.symm
         _ ≤ _ := by exact_mod_cast (le_abs_self a).trans ma
  refine ⟨fun j => w (.inl j)-w (.inr j),fun i => (signed_row M w i).ge.trans (fe i),?_⟩
  intro j
  change |w (.inl j)-w (.inr j)| ≤ (H:ℚ)
  have ln : 0 ≤ w (.inl j) := wn _
  have rn : 0 ≤ w (.inr j) := wn _
  apply abs_le.mpr
  constructor <;> linarith [bound (.inl j),bound (.inr j)]

/-- A bounded-volume decision promise. An infeasible integer system has empty
relaxation; a feasible one has an explicit positive-radius cube inside the
relaxation intersected with the finite search box. -/
theorem feasibility_box {R C : Type*} [Fintype R] [Fintype C] (M : Matrix R C ℤ)
    (b : R → ℤ) (K : ℕ) (kp : 1 ≤ K)
    (ab : ∀ i j, |M i j| ≤ (K:ℤ)) (bb : ∀ i, |b i| ≤ (K:ℤ)) :
    let A := M.map (Int.castRingHom ℚ)
    let H := certificateBound (Fintype.card R) K
    let F := perturbationDen (Fintype.card R) (Fintype.card C) K
    let U := Fintype.card C*K+1
    let r : ℚ := 1/((F:ℚ)*U)
    (¬∃ z, A *ᵥ z ≤ fun i => (b i:ℚ)+1/(F:ℚ)) ∨
      ∃ x, (A *ᵥ x ≤ fun i => (b i:ℚ)) ∧ 0 < r ∧ ∀ e : C → ℚ, (∀ j, |e j| ≤ r) →
        (A *ᵥ (x+e) ≤ fun i => (b i:ℚ)+1/(F:ℚ)) ∧ ∀ j, |(x+e) j| ≤ (H:ℚ)+1 := by
  intro A H F U r
  by_cases ok : ∃ x, A *ᵥ x ≤ fun i => (b i:ℚ)
  · obtain ⟨x,feas,cap⟩ := small_free_solution M b K kp ab bb ok
    obtain ⟨pos,box⟩ := relaxed_box M b K ab x feas
    have fu : 1 ≤ F*U := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have one : r ≤ 1 := by
      change 1/((F:ℚ)*U) ≤ 1
      apply one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) (by exact_mod_cast fu) |>.trans_eq
      norm_num
    refine Or.inr ⟨x,feas,pos,fun e eb => ⟨box e eb,fun j => ?_⟩⟩
    exact (abs_add_le (x j) (e j)).trans (add_le_add (cap j) ((eb j).trans one))
  · exact Or.inl (relaxed_infeasible M b K kp ab bb ok)

#print axioms small_free_solution
#print axioms feasibility_box
end KMeansLP
