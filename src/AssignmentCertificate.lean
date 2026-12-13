import ScaledLPCertificate
import IntegerScores
import OpenLpCertificateExponentBound
import OpenLpJointDimensionBound

namespace KMeansLP
open Matrix KMeansHistory
open scoped BigOperators

def assignmentRows (N : ℕ) := 6*N^2+8*N+3
def assignmentExponent (N : ℕ) := assignmentRows N*(2*assignmentRows N+8*N+3)

private theorem row_number (J F : Type*) [Fintype J] [Fintype F] :
    Fintype.card (Row J F ⊕ (Col J F ⊕ (Col J F ⊕ (Row J F ⊕ Unit)))) =
      6*Fintype.card J*Fintype.card F + 2*Fintype.card J + 6*Fintype.card F + 3 := by
  simp only [Row,Col,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit]
  ring

private theorem assignment_height (I : MetricInput) (F : Finset (Fin I.n)) :
    certificateBound (Fintype.card (Row I.clients F ⊕ (Col I.clients F ⊕
      (Col I.clients F ⊕ (Row I.clients F ⊕ Unit))))) (2^(4*I.encode.length+1))
        ≤ 2^assignmentExponent I.encode.length := by
  let N := I.encode.length
  have sub (S : Finset (Fin I.n)) : Fintype.card S ≤ N :=
    (show Fintype.card S ≤ I.n by simpa using Finset.card_le_univ S).trans I.dimension_length
  have bound := lp_joint_dimension_bound _ _ _ (sub I.clients) (sub F)
  rw [row_number]
  apply (certificate_bits _ _ (4*N+1) le_rfl).trans
  apply Nat.pow_le_pow_right (by decide)
  exact lp_certificate_exponent_bound _ _ N bound

theorem assignment_coeff {J F : Type*} [DecidableEq J] [DecidableEq F] {Q K : ℕ}
    (cap : Q ≤ K) : ∀ i j, Scaled Q K ((A (J:=J) (I:=F)) i j) := by
  rintro (j|⟨j,f⟩|u|f|⟨j,f⟩|f) (⟨j',g⟩|g) <;> simp only [A]
  all_goals first | exact Scaled.zero .. | exact Scaled.one cap |
    split <;> first | exact Scaled.zero .. | exact Scaled.one cap | exact (Scaled.one cap).neg

theorem assignment_rhs {J F : Type*} {Q K k : ℕ} (cap : Q ≤ K) (budgetCap : Q*k ≤ K) :
    ∀ i : Row J F, Scaled Q K (rhs k i) := by
  rintro (j|p|u|f|p|f) <;> simp only [rhs]
  all_goals first | exact Scaled.zero .. | exact Scaled.one cap | exact (Scaled.one cap).neg |
    exact ⟨(Q*k:ℕ),by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast budgetCap,by simp⟩

theorem assignment_data (I : MetricInput) (F : Finset (Fin I.n)) :
    let Q := I.commonDen^2
    let N := I.encode.length
    let K := 2^(4*N+1)
    Q ≤ K ∧ Q*I.k ≤ K ∧ ∀ j : Col I.clients F,
      Scaled Q K (obj (fun (j : I.clients) (i : F) => I.d j.val i.val) j) := by
  intro Q N K
  have two (a b : ℕ) (h : a ≤ b) : 2^a ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) h
  have dcap : Q ≤ 2^(2*N) := (Nat.pow_le_pow_left I.den_bound 2).trans_eq (by
    change (2^N)^2 = 2^(2*N)
    rw [←pow_mul,Nat.mul_comm])
  have kcap : I.k ≤ 2^N :=
    (I.capacity.trans (show I.facilities.card ≤ I.n by simpa using Finset.card_le_univ I.facilities)).trans
      (I.dimension_length.trans N.lt_two_pow_self.le)
  refine ⟨dcap.trans (two _ _ (by omega)),(Nat.mul_le_mul dcap kcap).trans ?_, ?_⟩
  · rw [←pow_add]
    exact two _ _ (by omega)
  · rintro (⟨j,i⟩|i)
    · apply Scaled.neg
      refine ⟨(I.integerDistance j i)^2,?_,?_⟩
      · have d := I.distance_magnitude j i
        have sq : ((I.integerDistance j i)^2).natAbs ≤ 2^(4*N) := by
          rw [pow_two,Int.natAbs_mul]
          exact (Nat.mul_le_mul d d).trans_eq (by rw [←pow_add]; congr 1; change 2*N+2*N=4*N; omega)
        rw [Int.abs_eq_natAbs]
        exact_mod_cast sq.trans (two _ _ (by omega) : 2^(4*N) ≤ K)
      · push_cast
        rw [I.integerDistance_eq,mul_pow]
        norm_cast
    · exact Scaled.zero ..

-- Port (Lean 4.34.1): `DecidableEq (Row _ _)` (a six-fold nested sum) exceeds the default
-- instance-synthesis size; the 4.20.1 proof found it with the default.
set_option synthInstance.maxSize 1024 in
/-- For every nonempty facility restriction of a valid rational metric input,
the actual squared assignment LP has a primal/dual optimality certificate.
A common positive denominator and every signed numerator occupy at most
assignmentExponent(N)+1 magnitude bits for input length N. -/
theorem metric_assignment_certificate (I : MetricInput) (F : Finset (Fin I.n)) (f : F) :
    let d := fun (j : I.clients) (i : F) => I.d j.val i.val
    let H := 2^assignmentExponent I.encode.length
    ∃ D : ℕ, 0 < D ∧ D ≤ H ∧ ∃ (x : Col I.clients F → ℚ) (y : Row I.clients F → ℚ),
      0 ≤ x ∧ A *ᵥ x ≤ rhs I.k ∧ 0 ≤ y ∧ A.transpose *ᵥ y = obj d ∧
      obj d ⬝ᵥ x = rhs I.k ⬝ᵥ y ∧ (∀ j, Scaled D H (x j)) ∧ ∀ i, Scaled D H (y i) := by
  intro d H
  rcases lp_result (A (J:=I.clients) (I:=F)) (rhs I.k) (obj d) with
    ⟨w,wn,ker,neg⟩ | ⟨z,w,p,n,dual,eq⟩ | ⟨v,ray,one⟩
  · exact (no_farkas (oneSite_feasible f I.k I.positive) wn ker neg).elim
  · have zn : 0 ≤ z := by
      rintro (⟨j,i⟩|i)
      · have h := p (xLower j i)
        rw [row_xLower] at h
        exact neg_nonpos.mp (show -x z j i ≤ 0 from h)
      · have h := p (yLower i)
        rw [row_yLower] at h
        exact neg_nonpos.mp (show -y z i ≤ 0 from h)
    obtain ⟨cap,bcap,cb⟩ := assignment_data I F
    obtain ⟨D,pos,dc,x',y',nn,p',n',de,eq',nx,ny⟩ := small_optimal_pair A (rhs I.k) (obj d)
      (pow_pos I.den_positive _) cap (assignment_coeff cap) (assignment_rhs cap bcap) cb z w zn p n dual eq
    have hc := assignment_height I F
    have mono {k : ℕ} (le : k ≤ H) {q : ℚ} (hq : Scaled D k q) : Scaled D H q := by
      obtain ⟨v,b,eq⟩ := hq
      exact ⟨v,b.trans (by exact_mod_cast le),eq⟩
    exact ⟨D,pos,dc.trans hc,x',y',nn,p',n',de,eq',fun j => mono hc (nx j),fun i => mono hc (ny i)⟩
  · exact (no_ray d v ray one).elim

#print axioms metric_assignment_certificate
end KMeansLP
