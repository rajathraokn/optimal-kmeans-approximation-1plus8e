import ScaledLPCertificate
namespace KMeansLP
open Matrix
open scoped BigOperators

private def eqRows {R C : Type*} (A : Matrix R C ℤ) (b : R → ℤ) : Matrix (C ⊕ Unit) R ℤ
  | .inl j,i => A i j
  | .inr _,i => b i

private def eqRhs {C : Type*} : C ⊕ Unit → ℤ
  | .inl _ => 0
  | .inr _ => -1

/-- Nonnegative normalized Farkas multipliers can be chosen with short
coordinates even when there are redundant constraints. -/
theorem bounded_infeasible_dual {R C : Type*} [Fintype R] [Fintype C]
    (M : Matrix R C ℤ) (b : R → ℤ) (K : ℕ) (kp : 1 ≤ K)
    (ab : ∀ i j, |M i j| ≤ (K:ℤ)) (bb : ∀ i, |b i| ≤ (K:ℤ))
    (no : ¬∃ x, M.map (Int.castRingHom ℚ) *ᵥ x ≤ fun i => (b i:ℚ)) :
    let A := M.map (Int.castRingHom ℚ)
    let B := fun i => (b i:ℚ)
    let H := certificateBound (Fintype.card C+1) K
    ∃ (y : R → ℚ) (D : ℕ), 0 < D ∧ D ≤ H ∧ 0 ≤ y ∧
      A.transpose *ᵥ y = 0 ∧ B ⬝ᵥ y = -1 ∧ ∀ i, Scaled D H (y i) := by
  intro A B H
  rcases farkas A B with feasible | ⟨y,nn,ker,neg⟩
  · exact (no feasible).elim
  let t := (-(B ⬝ᵥ y))⁻¹
  have pos : 0 < t := inv_pos.mpr (neg_pos.mpr neg)
  have vn : 0 ≤ t • y := fun i => mul_nonneg pos.le (nn i)
  have eq : A.transpose *ᵥ (t • y) = 0 := by rw [Matrix.mulVec_smul,ker,smul_zero]
  have val : B ⬝ᵥ (t • y) = -1 := by
    rw [dotProduct_smul,smul_eq_mul]
    dsimp [t]
    field_simp [neg.ne]
  have sol : (eqRows M b).map (Int.castRingHom ℚ) *ᵥ (t • y) = fun i => ((eqRhs i:ℤ):ℚ) := by
    funext j
    rcases j with j|u
    · exact congrFun eq j
    · change B ⬝ᵥ (t • y) = ((-1 : ℤ) : ℚ)
      simpa using val
  have bounds : ∀ i j, |eqRows M b i j| ≤ (K:ℤ) := by rintro (j|u) i; exacts [ab i j,bb i]
  have rhsBounds : ∀ i : C ⊕ Unit, |eqRhs i| ≤ (K:ℤ) := by
    rintro (j|u)
    · simp [eqRhs]
    · simpa [eqRhs] using (show (1:ℤ) ≤ K by exact_mod_cast kp)
  obtain ⟨D,dp,bd,z,zn,ze,zv⟩ := small_equalities (eqRows M b) eqRhs K bounds rhsBounds (t • y) vn sol
  simp only [Fintype.card_sum,Fintype.card_unit] at bd zv
  refine ⟨z,D,dp,bd,zn,funext (fun j => congrFun ze (.inl j)),?_,zv⟩
  have last := congrFun ze (.inr ())
  change B ⬝ᵥ z = ((-1 : ℤ) : ℚ) at last
  simpa using last

def perturbationDen (m n K : ℕ) := m*certificateBound (n+1) K+1

/-- An infeasible integer system remains infeasible after adding the same
positive rational slack to every right-hand side. Its denominator has
polynomial bit length for bounded input coefficient width. -/
theorem relaxed_infeasible {R C : Type*} [Fintype R] [Fintype C]
    (M : Matrix R C ℤ) (b : R → ℤ) (K : ℕ) (kp : 1 ≤ K)
    (ab : ∀ i j, |M i j| ≤ (K:ℤ)) (bb : ∀ i, |b i| ≤ (K:ℤ))
    (no : ¬∃ x, M.map (Int.castRingHom ℚ) *ᵥ x ≤ fun i => (b i:ℚ)) :
    let F := perturbationDen (Fintype.card R) (Fintype.card C) K
    ¬∃ x, M.map (Int.castRingHom ℚ) *ᵥ x ≤ fun i => (b i:ℚ)+1/(F:ℚ) := by
  intro F feasible
  obtain ⟨x,rows⟩ := feasible
  obtain ⟨y,D,dp,_,yn,ker,val,nums⟩ := bounded_infeasible_dual M b K kp ab bb no
  let H := certificateBound (Fintype.card C+1) K
  have dp' : (1:ℚ) ≤ D := by exact_mod_cast dp
  have ymax (i : R) : y i ≤ (H:ℚ) := by
    obtain ⟨z,zb,eq⟩ := nums i
    have le : (z:ℚ) ≤ H := by exact_mod_cast (le_abs_self z).trans zb
    calc y i ≤ D*y i := le_mul_of_one_le_left (yn i) dp'
         _ = _ := eq.symm
         _ ≤ _ := le
  have mass : (∑ i, y i) ≤ (Fintype.card R:ℚ)*H :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ymax i)).trans_eq (by simp)
  have fp : 0 < (F:ℚ) := by dsimp [F,perturbationDen]; positivity
  apply (no_farkas rows yn ker)
  change ∑ i, ((b i:ℚ)+1/(F:ℚ))*y i < 0
  simp only [add_mul,Finset.sum_add_distrib,←Finset.mul_sum]
  change ((fun i => (b i:ℚ)) ⬝ᵥ y) + 1/(F:ℚ)*(∑ i, y i) < 0
  rw [val,one_div,inv_mul_eq_div]
  have lt : (∑ i, y i) / F < 1 := (div_lt_one fp).mpr (mass.trans_lt (by
    change (Fintype.card R:ℚ)*H < ((Fintype.card R*H+1:ℕ):ℚ)
    push_cast; linarith))
  linarith

theorem perturbation_den_bits (m n K L : ℕ) (cap : K ≤ 2^L) :
    perturbationDen m n K ≤ 2^(m+(n+1)*(2*(n+1)+2*L+1)+1) := by
  have b := certificate_bits (n+1) K L cap
  have h := Nat.mul_le_mul m.lt_two_pow_self.le b
  rw [←pow_add] at h
  change m*certificateBound (n+1) K+1 ≤ _
  rw [show 2^(m+(n+1)*(2*(n+1)+2*L+1)+1)=2^(m+(n+1)*(2*(n+1)+2*L+1))*2 from pow_succ _ _]
  have pos : 0 < 2^(m+(n+1)*(2*(n+1)+2*L+1)) := pow_pos (by decide) _
  omega

/-- Around a feasible point, the relaxed system contains the entire
coordinate box of this positive rational radius, including for a
lower-dimensional original feasible set. -/
theorem relaxed_box {R C : Type*} [Fintype R] [Fintype C]
    (M : Matrix R C ℤ) (b : R → ℤ) (K : ℕ)
    (ab : ∀ i j, |M i j| ≤ (K:ℤ)) (x : C → ℚ)
    (feas : M.map (Int.castRingHom ℚ) *ᵥ x ≤ fun i => (b i:ℚ)) :
    let F := perturbationDen (Fintype.card R) (Fintype.card C) K
    let U := Fintype.card C*K+1
    let r : ℚ := 1/((F:ℚ)*U)
    0 < r ∧ ∀ e : C → ℚ, (∀ j, |e j| ≤ r) →
      M.map (Int.castRingHom ℚ) *ᵥ (x+e) ≤ fun i => (b i:ℚ)+1/(F:ℚ) := by
  intro F U r
  have fp : 0 < (F:ℚ) := by dsimp [F,perturbationDen]; positivity
  have up : 0 < (U:ℚ) := by dsimp [U]; positivity
  have rp : 0 < r := one_div_pos.mpr (mul_pos fp up)
  refine ⟨rp,?_⟩
  intro e eb i
  have prod (j : C) : (M i j:ℚ)*e j ≤ K*r := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (by exact_mod_cast ab i j) (eb j) (abs_nonneg _) (Nat.cast_nonneg K)
  have changeRow : (M.map (Int.castRingHom ℚ) *ᵥ e) i ≤ (Fintype.card C:ℚ)*(K*r) :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => prod j)).trans_eq (by simp)
  have cap : (Fintype.card C:ℚ)*(K*r) ≤ 1/(F:ℚ) := by
    rw [←mul_assoc]
    calc
      _ ≤ (U:ℚ)*r := mul_le_mul_of_nonneg_right (by dsimp [U]; push_cast; linarith) rp.le
      _ = _ := by dsimp [r]; field_simp
  rw [Matrix.mulVec_add,Pi.add_apply]
  exact add_le_add (feas i) (changeRow.trans cap)

#print axioms bounded_infeasible_dual
#print axioms relaxed_infeasible
#print axioms relaxed_box
#print axioms perturbation_den_bits
end KMeansLP
