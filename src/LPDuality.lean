import LPFarkas

/-! The trichotomy `KMeansLP.Result` for every finite rational LP
`maximize c ⬝ z subject to a z ≤ b`: a Farkas certificate of infeasibility,
an optimal primal/dual pair with equal objective values, or an improving
recession direction.  The proof derives it from `farkas`; no external
optimization library is used.  Consequently the squared assignment LP of
`LPMatrix` has an exact rational optimal primal/dual pair
(`assignment_exists_rat`). -/
namespace KMeansLP
open Matrix
open scoped BigOperators

section Duality
variable {R C : Type*} [Fintype R] [Fintype C]

theorem weak_duality (a : Matrix R C ℚ) (b : R → ℚ) (c : C → ℚ) (z : C → ℚ) (w : R → ℚ)
    (hz : a *ᵥ z ≤ b) (hw : 0 ≤ w) (hc : a.transpose *ᵥ w = c) : c ⬝ᵥ z ≤ b ⬝ᵥ w := by
  have h := dotProduct_le_dotProduct_of_nonneg_left hz hw
  rw [← hc]
  calc (a.transpose *ᵥ w) ⬝ᵥ z = w ⬝ᵥ (a *ᵥ z) := by
        rw [mulVec_transpose, ← dotProduct_mulVec]
    _ ≤ w ⬝ᵥ b := h
    _ = b ⬝ᵥ w := dotProduct_comm _ _

variable [DecidableEq R]

/-- Constraints `aᵀ w ≤ c`, `-aᵀ w ≤ -c`, `-w ≤ 0` of the dual. -/
def dualRows (a : Matrix R C ℚ) : Matrix (C ⊕ (C ⊕ R)) R ℚ
  | .inl j, i => a i j
  | .inr (.inl j), i => -a i j
  | .inr (.inr r), i => if r = i then -1 else 0

def dualRhs (c : C → ℚ) : C ⊕ (C ⊕ R) → ℚ
  | .inl j => c j
  | .inr (.inl j) => -c j
  | .inr (.inr _) => 0

omit [Fintype C] in
theorem dual_feasible (a : Matrix R C ℚ) (c : C → ℚ) (w : R → ℚ)
    (h : dualRows a *ᵥ w ≤ dualRhs c) : a.transpose *ᵥ w = c ∧ 0 ≤ w := by
  constructor
  · funext j
    have up := h (.inl j)
    have down := h (.inr (.inl j))
    simp only [mulVec, dotProduct, dualRows, dualRhs, transpose_apply, neg_mul,
      Finset.sum_neg_distrib, neg_le_neg_iff] at up down ⊢
    exact le_antisymm up down
  · intro r
    have s := h (.inr (.inr r))
    simp only [mulVec, dotProduct, dualRows, dualRhs, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Left.neg_nonpos_iff] at s
    exact s

theorem dual_certificate (a : Matrix R C ℚ) (y : C ⊕ (C ⊕ R) → ℚ)
    (ker : (dualRows a).transpose *ᵥ y = 0) (i : R) :
    (a *ᵥ (fun j => y (.inl j))) i - (a *ᵥ (fun j => y (.inr (.inl j)))) i - y (.inr (.inr i)) = 0 := by
  have h := congrFun ker i
  simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, dualRows, ite_mul,
    neg_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Pi.zero_apply] at h ⊢
  linarith

omit [DecidableEq R] in
theorem dualRhs_dot (c : C → ℚ) (y : C ⊕ (C ⊕ R) → ℚ) :
    dualRhs c ⬝ᵥ y = c ⬝ᵥ (fun j => y (.inl j)) - c ⬝ᵥ (fun j => y (.inr (.inl j))) := by
  simp only [dotProduct, Fintype.sum_sum_type, dualRhs, neg_mul, Finset.sum_neg_distrib,
    zero_mul, Finset.sum_const_zero, add_zero]
  ring

/-- Primal feasibility, dual feasibility, and the reversed duality gap. -/
def jointRows (a : Matrix R C ℚ) (b : R → ℚ) (c : C → ℚ) :
    Matrix (R ⊕ (C ⊕ (C ⊕ (R ⊕ Unit)))) (C ⊕ R) ℚ
  | .inl i, .inl j => a i j
  | .inl _, .inr _ => 0
  | .inr (.inl _), .inl _ => 0
  | .inr (.inl j), .inr i => a i j
  | .inr (.inr (.inl _)), .inl _ => 0
  | .inr (.inr (.inl j)), .inr i => -a i j
  | .inr (.inr (.inr (.inl _))), .inl _ => 0
  | .inr (.inr (.inr (.inl r))), .inr i => if r = i then -1 else 0
  | .inr (.inr (.inr (.inr _))), .inl j => -c j
  | .inr (.inr (.inr (.inr _))), .inr i => b i

def jointRhs (b : R → ℚ) (c : C → ℚ) : R ⊕ (C ⊕ (C ⊕ (R ⊕ Unit))) → ℚ
  | .inl i => b i
  | .inr (.inl j) => c j
  | .inr (.inr (.inl j)) => -c j
  | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem joint_feasible (a : Matrix R C ℚ) (b : R → ℚ) (c : C → ℚ) (x : C ⊕ R → ℚ)
    (h : jointRows a b c *ᵥ x ≤ jointRhs b c) :
    a *ᵥ (fun j => x (.inl j)) ≤ b ∧ 0 ≤ (fun i => x (.inr i)) ∧
      a.transpose *ᵥ (fun i => x (.inr i)) = c ∧
      b ⬝ᵥ (fun i => x (.inr i)) ≤ c ⬝ᵥ (fun j => x (.inl j)) := by
  refine ⟨fun i => ?_, fun r => ?_, ?_, ?_⟩
  · have p := h (.inl i)
    simpa only [mulVec, dotProduct, Fintype.sum_sum_type, jointRows, jointRhs, zero_mul,
      Finset.sum_const_zero, add_zero] using p
  · have s := h (.inr (.inr (.inr (.inl r))))
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, jointRows, jointRhs, zero_mul,
      Finset.sum_const_zero, zero_add, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Left.neg_nonpos_iff] at s
    exact s
  · funext j
    have up := h (.inr (.inl j))
    have down := h (.inr (.inr (.inl j)))
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, jointRows, jointRhs, zero_mul,
      Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff,
      transpose_apply] at up down ⊢
    exact le_antisymm up down
  · have g := h (.inr (.inr (.inr (.inr ()))))
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, jointRows, jointRhs, neg_mul,
      Finset.sum_neg_distrib] at g ⊢
    linarith

theorem joint_certificate (a : Matrix R C ℚ) (b : R → ℚ) (c : C → ℚ)
    (y : R ⊕ (C ⊕ (C ⊕ (R ⊕ Unit))) → ℚ) (ker : (jointRows a b c).transpose *ᵥ y = 0) :
    (∀ j, (a.transpose *ᵥ (fun i => y (.inl i))) j = y (.inr (.inr (.inr (.inr ())))) * c j) ∧
    (∀ i, (a *ᵥ (fun j => y (.inr (.inr (.inl j))))) i - (a *ᵥ (fun j => y (.inr (.inl j)))) i =
      y (.inr (.inr (.inr (.inr ())))) * b i - y (.inr (.inr (.inr (.inl i))))) := by
  constructor
  · intro j
    have h := congrFun ker (.inl j)
    simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, jointRows, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, neg_mul, Finset.univ_unique,
      Finset.sum_singleton, Pi.zero_apply] at h ⊢
    linarith
  · intro i
    have h := congrFun ker (.inr i)
    simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, jointRows, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, neg_mul, Finset.sum_neg_distrib, ite_mul,
      one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.univ_unique,
      Finset.sum_singleton, Pi.zero_apply] at h ⊢
    linarith

omit [DecidableEq R] in
theorem jointRhs_dot (b : R → ℚ) (c : C → ℚ) (y : R ⊕ (C ⊕ (C ⊕ (R ⊕ Unit))) → ℚ) :
    jointRhs b c ⬝ᵥ y = b ⬝ᵥ (fun i => y (.inl i)) + c ⬝ᵥ (fun j => y (.inr (.inl j))) -
      c ⬝ᵥ (fun j => y (.inr (.inr (.inl j)))) := by
  simp only [dotProduct, Fintype.sum_sum_type, jointRhs, neg_mul, Finset.sum_neg_distrib,
    zero_mul, Finset.sum_const_zero, add_zero]
  ring

end Duality

/-- Every finite rational LP is infeasible (with a Farkas certificate), has an
optimal primal/dual pair with equal values, or is unbounded along a ray. -/
theorem lp_result {R C : Type*} [Fintype R] [Fintype C] (a : Matrix R C ℚ) (b : R → ℚ)
    (c : C → ℚ) : Result a b c := by
  classical
  rcases farkas a b with ⟨z0, hz0⟩ | infeasible
  swap
  · exact Or.inl infeasible
  rcases farkas (dualRows a) (dualRhs c) with ⟨w0, hw0⟩ | ⟨y, hy, ker, neg⟩
  swap
  · -- The dual is infeasible: an improving ray.
    right; right
    let s : C → ℚ := fun j => y (.inl j)
    let t : C → ℚ := fun j => y (.inr (.inl j))
    let r : C → ℚ := t - s
    have ray : a *ᵥ r ≤ 0 := by
      intro i
      have h := dual_certificate a y ker i
      have v := hy (.inr (.inr i))
      simp only [r, mulVec_sub, Pi.sub_apply, Pi.zero_apply] at h v ⊢
      change (a *ᵥ t) i - (a *ᵥ s) i ≤ 0
      change (a *ᵥ s) i - (a *ᵥ t) i - y (.inr (.inr i)) = 0 at h
      linarith
    have gain : 0 < c ⬝ᵥ r := by
      rw [dualRhs_dot] at neg
      simp only [r, dotProduct_sub]
      change c ⬝ᵥ s - c ⬝ᵥ t < 0 at neg
      linarith
    refine ⟨(c ⬝ᵥ r)⁻¹ • r, ?_, ?_⟩
    · intro i
      rw [mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr gain.le) (ray i)
    · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ gain.ne']
  obtain ⟨hw0eq, hw0nn⟩ := dual_feasible a c w0 hw0
  rcases farkas (jointRows a b c) (jointRhs b c) with ⟨x, hx⟩ | ⟨y, hy, ker, neg⟩
  · -- An optimal pair.
    obtain ⟨primal, nonneg, dual, gap⟩ := joint_feasible a b c x hx
    exact Or.inr (Or.inl ⟨_, _, primal, nonneg, dual,
      le_antisymm (weak_duality a b c _ _ primal nonneg dual) gap⟩)
  · exfalso
    obtain ⟨col, row⟩ := joint_certificate a b c y ker
    rw [jointRhs_dot] at neg
    let l : R → ℚ := fun i => y (.inl i)
    let s : C → ℚ := fun j => y (.inr (.inl j))
    let t : C → ℚ := fun j => y (.inr (.inr (.inl j)))
    let v : R → ℚ := fun i => y (.inr (.inr (.inr (.inl i))))
    let τ : ℚ := y (.inr (.inr (.inr (.inr ()))))
    have hl : 0 ≤ l := fun i => hy (.inl i)
    have hv : 0 ≤ v := fun i => hy (.inr (.inr (.inr (.inl i))))
    have hτ : 0 ≤ τ := hy (.inr (.inr (.inr (.inr ()))))
    change b ⬝ᵥ l + c ⬝ᵥ s - c ⬝ᵥ t < 0 at neg
    have move : ∀ i, (a *ᵥ (t - s)) i = τ * b i - v i := fun i => by
      rw [mulVec_sub]; exact row i
    rcases hτ.lt_or_eq with pos | zero
    · -- Scale to a primal and a dual feasible point violating weak duality.
      have dualL : a.transpose *ᵥ (τ⁻¹ • l) = c := by
        funext j
        rw [mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [col j, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]
      have nnL : 0 ≤ τ⁻¹ • l := fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact mul_nonneg (inv_nonneg.mpr pos.le) (hl i)
      have primalZ : a *ᵥ (τ⁻¹ • (t - s)) ≤ b := fun i => by
        rw [mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [move i, mul_sub, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]
        have : 0 ≤ τ⁻¹ * v i := mul_nonneg (inv_nonneg.mpr pos.le) (hv i)
        linarith
      have weak := weak_duality a b c _ _ primalZ nnL dualL
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_sub] at weak
      have := (mul_le_mul_iff_right₀ (inv_pos.mpr pos)).mp weak
      linarith
    · -- τ = 0: compare with the feasible points z0 and w0.
      have zero' : y (.inr (.inr (.inr (.inr ())))) = 0 := zero.symm
      have col0 : a.transpose *ᵥ l = 0 := by
        funext j; rw [col j, zero', zero_mul]; rfl
      have recession : a *ᵥ (t - s) ≤ 0 := fun i => by
        rw [move i, ← zero, zero_mul, zero_sub]
        simpa using hv i
      have one := weak_duality a b 0 z0 l hz0 hl col0
      have two := weak_duality a 0 c (t - s) w0 recession hw0nn hw0eq
      simp only [zero_dotProduct, dotProduct_sub] at one two
      linarith

#print axioms lp_result

/-- The squared assignment LP has an exact rational optimal primal/dual pair,
for every positive budget and every nonempty finite facility index type.
This replaces the external optimizer hypothesis of
`assignment_from_fin_solver` by the proved trichotomy `lp_result`. -/
theorem assignment_exists_rat {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J]
    [DecidableEq I] (d : J → I → ℚ) (k : ℕ) (hk : 0 < k) (f : I) :
    Nonempty (Assignment d k) :=
  assignment_from_fin_solver d k hk f (fun _ _ _ _ a b c => lp_result a b c)

#print axioms assignment_exists_rat
end KMeansLP
