import SmallLPCertificate
import LPDuality

namespace KMeansLP
open Matrix
open scoped BigOperators

/-- An integer of height at most K represents the coefficient after clearing Q. -/
def Scaled (Q K : ℕ) (x : ℚ) : Prop := ∃ a : ℤ, |a| ≤ (K:ℤ) ∧ (a:ℚ) = Q*x

theorem Scaled.zero (Q K : ℕ) : Scaled Q K 0 := ⟨0,by simp,by simp⟩

theorem Scaled.one {Q K : ℕ} (h : Q ≤ K) : Scaled Q K 1 :=
  ⟨(Q:ℤ),by simpa using (show (Q:ℤ) ≤ K by exact_mod_cast h),by simp⟩

theorem Scaled.neg {Q K : ℕ} {a : ℚ} (h : Scaled Q K a) : Scaled Q K (-a) := by
  obtain ⟨z,zb,eq⟩ := h
  exact ⟨-z,by simpa only [abs_neg] using zb,by rw [Int.cast_neg,eq,mul_neg]⟩

/-- Clearing a fixed positive denominator preserves every row comparison. -/
theorem small_scaled_inequalities {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℚ) (b : R → ℚ) {Q K : ℕ} (qp : 0 < Q) (kp : 1 ≤ K)
    (ab : ∀ i j, Scaled Q K (A i j)) (bb : ∀ i, Scaled Q K (b i))
    (v : C → ℚ) (vn : 0 ≤ v) (sol : A *ᵥ v ≤ b) :
    let H := certificateBound (Fintype.card R) K
    ∃ D : ℕ, 0 < D ∧ D ≤ H ∧ ∃ x : C → ℚ, 0 ≤ x ∧ A *ᵥ x ≤ b ∧
      ∀ j, ∃ a : ℤ, |a| ≤ (H:ℤ) ∧ (a:ℚ) = D*x j := by
  classical
  choose az azb aze using ab
  choose bz bzb bze using bb
  let M : Matrix R C ℤ := az
  have cmp (x : C → ℚ) : M.map (Int.castRingHom ℚ) *ᵥ x ≤ (fun i => (bz i:ℚ)) ↔ A *ᵥ x ≤ b := by
    have row (i : R) : (M.map (Int.castRingHom ℚ) *ᵥ x) i = Q*(A *ᵥ x) i := by
      change ∑ j, (az i j:ℚ)*x j = (Q:ℚ)*∑ j, A i j*x j
      simp only [Finset.mul_sum,aze,mul_assoc]
    have pos : 0 < (Q:ℚ) := by exact_mod_cast qp
    constructor
    · intro h i
      exact (mul_le_mul_iff_right₀ pos).mp (by simpa only [←row,←bze] using h i)
    · intro h i
      change (M.map (Int.castRingHom ℚ) *ᵥ x) i ≤ (bz i:ℚ)
      rw [row,bze]
      exact (mul_le_mul_iff_right₀ pos).mpr (h i)
  obtain ⟨D,dp,bd,x,nn,hx,nums⟩ := small_inequalities M bz K kp azb bzb v vn ((cmp v).mpr sol)
  exact ⟨D,dp,bd,x,nn,(cmp x).mp hx,nums⟩

section Joint
variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]

private theorem joint_pack (a : Matrix R C ℚ) (b : R → ℚ) (c : C → ℚ)
    (z : C → ℚ) (w : R → ℚ) (p : a *ᵥ z ≤ b) (n : 0 ≤ w)
    (e : a.transpose *ᵥ w = c) (val : c ⬝ᵥ z = b ⬝ᵥ w) :
    jointRows a b c *ᵥ Sum.elim z w ≤ jointRhs b c := by
  rintro (i|j|j|i|u)
  · simpa only [mulVec,dotProduct,Fintype.sum_sum_type,jointRows,jointRhs,Sum.elim_inl,
      Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero] using p i
  · simpa only [mulVec,dotProduct,Fintype.sum_sum_type,jointRows,jointRhs,Sum.elim_inl,
      Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,transpose_apply] using (congrFun e j).le
  · simpa only [mulVec,dotProduct,Fintype.sum_sum_type,jointRows,jointRhs,Sum.elim_inl,
      Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,transpose_apply,neg_mul,
      Finset.sum_neg_distrib,neg_le_neg_iff] using (congrFun e j).symm.le
  · simpa only [mulVec,dotProduct,Fintype.sum_sum_type,jointRows,jointRhs,Sum.elim_inl,
      Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,ite_mul,neg_mul,one_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,Left.neg_nonpos_iff,Pi.zero_apply] using n i
  · simp only [mulVec,dotProduct,Fintype.sum_sum_type,jointRows,jointRhs,Sum.elim_inl,
      Sum.elim_inr,neg_mul,Finset.sum_neg_distrib] at val ⊢
    linarith

/-- Short primal and dual certificates, with a single scale for both and exact
equality of their objective values. The proof only requires integerizable
data and existence of a nonnegative optimal pair. -/
theorem small_optimal_pair (a : Matrix R C ℚ) (b : R → ℚ) (c : C → ℚ)
    {Q K : ℕ} (qp : 0 < Q) (qk : Q ≤ K)
    (ab : ∀ i j, Scaled Q K (a i j)) (bb : ∀ i, Scaled Q K (b i)) (cb : ∀ j, Scaled Q K (c j))
    (z : C → ℚ) (w : R → ℚ) (zn : 0 ≤ z) (p : a *ᵥ z ≤ b) (n : 0 ≤ w)
    (e : a.transpose *ᵥ w = c) (val : c ⬝ᵥ z = b ⬝ᵥ w) :
    let H := certificateBound (Fintype.card (R ⊕ (C ⊕ (C ⊕ (R ⊕ Unit))))) K
    ∃ D : ℕ, 0 < D ∧ D ≤ H ∧ ∃ (x : C → ℚ) (y : R → ℚ), 0 ≤ x ∧ a *ᵥ x ≤ b ∧
      0 ≤ y ∧ a.transpose *ᵥ y = c ∧ c ⬝ᵥ x = b ⬝ᵥ y ∧
      (∀ j, Scaled D H (x j)) ∧ ∀ i, Scaled D H (y i) := by
  have ja : ∀ i j, Scaled Q K (jointRows a b c i j) := by
    rintro (i|j|j|r|u) (s|t) <;> simp only [jointRows]
    all_goals first | exact ab .. | exact (ab ..).neg | exact Scaled.zero .. |
      exact (cb _).neg | exact bb _ | split <;> first | exact (Scaled.one qk).neg | exact Scaled.zero ..
  have jb : ∀ i, Scaled Q K (jointRhs b c i) := by
    rintro (i|j|j|r|u) <;> first | exact bb _ | exact cb _ | exact (cb _).neg | exact Scaled.zero ..
  have nn : 0 ≤ Sum.elim z w := by rintro (j|i); exacts [zn j,n i]
  obtain ⟨D,dp,cap,v,vn,feas,nums⟩ := small_scaled_inequalities _ _ qp (qp.trans_le qk)
    ja jb _ nn (joint_pack a b c z w p n e val)
  obtain ⟨pr,du,de,le⟩ := joint_feasible a b c v feas
  exact ⟨D,dp,cap,_,_,fun j => vn (.inl j),pr,du,de,(weak_duality a b c _ _ pr du de).antisymm le,
    fun j => nums (.inl j),fun i => nums (.inr i)⟩
end Joint
#print axioms small_optimal_pair
end KMeansLP
