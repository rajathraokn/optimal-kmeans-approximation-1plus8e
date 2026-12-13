import AssignmentCertificate
import OpenLpScaledRow

namespace KMeansLP
open Matrix KMeansHistory
open scoped BigOperators

/-- Executable integer check on supplied primal and dual numerators.
All comparisons use a single positive common denominator. -/
def verifyOptimal {R C : Type*} [Fintype R] [Fintype C]
    (M : Matrix R C ℤ) (b : R → ℤ) (c : C → ℤ) (D : ℕ) (u : C → ℤ) (v : R → ℤ) : Bool :=
  decide (0 < D ∧ (∀ j, 0 ≤ u j) ∧ (∀ i, (M *ᵥ u) i ≤ (D:ℤ)*b i) ∧
    (∀ i, 0 ≤ v i) ∧ (∀ j, (M.transpose *ᵥ v) j = (D:ℤ)*c j) ∧ c ⬝ᵥ u = b ⬝ᵥ v)

def clearCoeff (Q : ℕ) (x : ℚ) : ℤ := ⌊(Q:ℚ)*x⌋

theorem Scaled.clear {Q K : ℕ} {x : ℚ} (h : Scaled Q K x) :
    (clearCoeff Q x:ℚ) = Q*x := by
  obtain ⟨a,_,eq⟩ := h
  rw [clearCoeff,←eq,Int.floor_intCast]

private theorem scaled_dot {C : Type*} [Fintype C] (Q D : ℕ) (A u : C → ℤ) (a x : C → ℚ)
    (ae : ∀ i, (A i:ℚ) = Q*a i) (ue : ∀ i, (u i:ℚ) = D*x i) :
    ((A ⬝ᵥ u : ℤ):ℚ) = (Q*D:ℕ)*(a ⬝ᵥ x) := by
  have eq := lp_scaled_row Finset.univ A u x D (fun i _ => ue i)
  change ((∑ i, A i*u i : ℤ):ℚ) = _
  rw [eq]
  simp only [ae,dotProduct,Nat.cast_mul,mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact equivalence between the integer checker and rational optimality
conditions, for the represented input data and solution. -/
theorem verifyOptimal_iff {R C : Type*} [Fintype R] [Fintype C]
    (a : Matrix R C ℚ) (b : R → ℚ) (c : C → ℚ) (M : Matrix R C ℤ) (B : R → ℤ) (C' : C → ℤ)
    (Q D : ℕ) (qp : 0 < Q) (dp : 0 < D) (u : C → ℤ) (v : R → ℤ) (x : C → ℚ) (y : R → ℚ)
    (ae : ∀ i j, (M i j:ℚ) = Q*a i j) (be : ∀ i, (B i:ℚ) = Q*b i)
    (ce : ∀ j, (C' j:ℚ) = Q*c j) (ue : ∀ j, (u j:ℚ) = D*x j) (ve : ∀ i, (v i:ℚ) = D*y i) :
    verifyOptimal M B C' D u v = true ↔
      0 ≤ x ∧ a *ᵥ x ≤ b ∧ 0 ≤ y ∧ a.transpose *ᵥ y = c ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  have pd : 0 < (D:ℚ) := by exact_mod_cast dp
  have pq : 0 < ((Q*D:ℕ):ℚ) := by exact_mod_cast Nat.mul_pos qp dp
  have pos (s : ℤ) (z : ℚ) (h : (s:ℚ) = D*z) : 0 ≤ s ↔ 0 ≤ z := by
    rw [← Int.cast_nonneg_iff (R:=ℚ),h,mul_nonneg_iff_of_pos_left pd]
  have factor (t : ℤ) (r : ℚ) (e : (t:ℚ) = Q*r) : (((D:ℤ)*t:ℤ):ℚ) = (Q*D:ℕ)*r := by
    push_cast; rw [e]; ring
  have pr (i : R) : (M *ᵥ u) i ≤ (D:ℤ)*B i ↔ (a *ᵥ x) i ≤ b i := by
    rw [←Int.cast_le (R:=ℚ),factor _ _ (be i)]
    change ((M i ⬝ᵥ u : ℤ):ℚ) ≤ _ ↔ _
    rw [scaled_dot Q D _ _ _ _ (ae i) ue,mul_le_mul_iff_right₀ pq]
    rfl
  have du (j : C) : (M.transpose *ᵥ v) j = (D:ℤ)*C' j ↔ (a.transpose *ᵥ y) j = c j := by
    rw [←Int.cast_inj (α:=ℚ),factor _ _ (ce j)]
    change (((fun i => M i j) ⬝ᵥ v : ℤ):ℚ) = _ ↔ _
    rw [scaled_dot Q D _ _ _ _ (fun i => ae i j) ve,mul_right_inj' pq.ne']
    rfl
  have obj : C' ⬝ᵥ u = B ⬝ᵥ v ↔ c ⬝ᵥ x = b ⬝ᵥ y := by
    rw [←Int.cast_inj (α:=ℚ),scaled_dot Q D _ _ _ _ ce ue,scaled_dot Q D _ _ _ _ be ve,
      mul_right_inj' pq.ne']
  rw [verifyOptimal,decide_eq_true_eq]
  constructor
  · rintro ⟨_,un,up,vn,vt,o⟩
    exact ⟨fun j => (pos _ _ (ue j)).mp (un j),fun i => (pr i).mp (up i),
      fun i => (pos _ _ (ve i)).mp (vn i),funext fun j => (du j).mp (vt j),obj.mp o⟩
  · rintro ⟨xn,xp,yn,yt,o⟩
    exact ⟨dp,fun j => (pos _ _ (ue j)).mpr (xn j),fun i => (pr i).mpr (xp i),
      fun i => (pos _ _ (ve i)).mpr (yn i),fun j => (du j).mpr (congrFun yt j),obj.mpr o⟩

/-- Integer verification on the squared assignment LP induced by the supplied
client and facility sets. All row types and sums are finite and executable. -/
def verifyAssignment (I : MetricInput) (F : Finset (Fin I.n)) (D : ℕ)
    (u : Col I.clients F → ℤ) (v : Row I.clients F → ℤ) : Bool :=
  let Q := I.commonDen^2
  let d := fun (j : I.clients) (i : F) => I.d j.val i.val
  verifyOptimal (fun i j => clearCoeff Q (A i j)) (fun i => clearCoeff Q (rhs I.k i))
    (fun j => clearCoeff Q (obj d j)) D u v

private theorem metric_check {I : MetricInput} {F : Finset (Fin I.n)} {D : ℕ} (dp : 0 < D)
    {u : Col I.clients F → ℤ} {v : Row I.clients F → ℤ} {z : Col I.clients F → ℚ} {w : Row I.clients F → ℚ}
    (ue : ∀ j, (u j:ℚ) = D*z j) (ve : ∀ i, (v i:ℚ) = D*w i) :
    let d := fun (j : I.clients) (i : F) => I.d j.val i.val
    verifyAssignment I F D u v = true ↔
      0 ≤ z ∧ A *ᵥ z ≤ rhs I.k ∧ 0 ≤ w ∧ A.transpose *ᵥ w = obj d ∧ obj d ⬝ᵥ z = rhs I.k ⬝ᵥ w := by
  intro d
  obtain ⟨cap,bc,oc⟩ := assignment_data I F
  exact verifyOptimal_iff _ _ _ _ _ _ _ _ (pow_pos I.den_positive _) dp _ _ _ _
    (fun i j => (assignment_coeff cap i j).clear) (fun i => (assignment_rhs cap bc i).clear)
    (fun j => (oc j).clear) ue ve

/-- Acceptance supplies a rational optimal assignment by decoding the exact
submitted integers. -/
theorem verifyAssignment_sound (I : MetricInput) (F : Finset (Fin I.n)) (D : ℕ)
    (u : Col I.clients F → ℤ) (v : Row I.clients F → ℤ) (ok : verifyAssignment I F D u v = true) :
    let d := fun (j : I.clients) (i : F) => I.d j.val i.val
    let x := fun j => (u j:ℚ)/D
    let y := fun i => (v i:ℚ)/D
    0 < D ∧ A *ᵥ x ≤ rhs I.k ∧ 0 ≤ y ∧ A.transpose *ᵥ y = obj d ∧ obj d ⬝ᵥ x = rhs I.k ⬝ᵥ y := by
  have good := ok
  simp only [verifyAssignment,verifyOptimal,decide_eq_true_eq] at good
  have dp := good.1
  have id (t : ℤ) : (t:ℚ) = D*((t:ℚ)/D) := by
    field_simp [show (D:ℚ) ≠ 0 by exact_mod_cast dp.ne']
  exact ⟨dp,((metric_check dp (fun j => id (u j)) (fun i => id (v i))).mp ok).2⟩

/-- Every nonempty restricted facility set admits a certificate accepted by
the executable checker whose common denominator and all signed numerators
have polynomial binary length in the original metric encoding. -/
theorem verifyAssignment_complete (I : MetricInput) (F : Finset (Fin I.n)) (f : F) :
    let H := 2^assignmentExponent I.encode.length
    ∃ (D : ℕ) (u : Col I.clients F → ℤ) (v : Row I.clients F → ℤ),
      0 < D ∧ D ≤ H ∧ (∀ j, (u j).natAbs ≤ H) ∧ (∀ i, (v i).natAbs ≤ H) ∧
        verifyAssignment I F D u v = true := by
  intro H
  obtain ⟨D,dp,bd,z,w,zn,pr,du,de,eq,zv,wv⟩ := metric_assignment_certificate I F f
  choose u ub ue using zv
  choose v vb ve using wv
  have conv (a : ℤ) (h : |a| ≤ (H:ℤ)) : a.natAbs ≤ H := by
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  exact ⟨D,u,v,dp,bd,fun j => conv _ (ub j),fun i => conv _ (vb i),
    (metric_check dp ue ve).mpr ⟨zn,pr,du,de,eq⟩⟩

#print axioms verifyOptimal_iff
#print axioms verifyAssignment_sound
#print axioms verifyAssignment_complete
end KMeansLP
