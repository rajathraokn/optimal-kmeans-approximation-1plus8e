import PivotCircuitBounds

namespace KMeansLP
open KMeansPivot Matrix
open scoped BigOperators

/-- Uniform numerator and denominator bound for feasible nonnegative integer
systems with m equations and entry magnitudes at most K. -/
def certificateBound (m K : ℕ) := m.factorial*(m*K^2+1)^m

theorem certificate_bits (m K L : ℕ) (cap : K ≤ 2^L) :
    certificateBound m K ≤ 2^(m*(2*m+2*L+1)) := by
  have one : 1 ≤ 2^(m+2*L) := Nat.one_le_two_pow
  have mb : m*K^2+1 ≤ 2^(m+2*L+1) := by
    have le := Nat.mul_le_mul m.lt_two_pow_self.le (Nat.pow_le_pow_left cap 2)
    rw [←pow_mul,←pow_add,Nat.mul_comm L 2] at le
    rw [show 2^(m+2*L+1)=2^(m+2*L)*2 from pow_succ _ _]
    omega
  calc
    _ ≤ (2^m)^m * (2^(m+2*L+1))^m :=
      Nat.mul_le_mul (m.factorial_le_pow.trans (Nat.pow_le_pow_left m.lt_two_pow_self.le m))
        (Nat.pow_le_pow_left mb m)
    _ = _ := by rw [←pow_mul,←pow_mul,←pow_add]; congr 1; ring

/-- An exact nonnegative solution of an integer linear system can be chosen
with a short common denominator and short signed integer numerators. The
bound is independent of the originally supplied solution. -/
theorem small_equalities {R C : Type*} [Fintype R] [Fintype C] (A : Matrix R C ℤ) (b : R → ℤ)
    (K : ℕ) (ab : ∀ i j, |A i j| ≤ (K:ℤ)) (bb : ∀ i, |b i| ≤ (K:ℤ))
    (w : C → ℚ) (wn : 0 ≤ w) (sol : A.map (Int.castRingHom ℚ) *ᵥ w = fun i => (b i:ℚ)) :
    let H := certificateBound (Fintype.card R) K
    ∃ D : ℕ, 0 < D ∧ D ≤ H ∧ ∃ x : C → ℚ, 0 ≤ x ∧
      A.map (Int.castRingHom ℚ) *ᵥ x = (fun i => (b i:ℚ)) ∧ ∀ j, ∃ a : ℤ,
        |a| ≤ (H:ℤ) ∧ (a:ℚ) = D*x j := by
  classical
  letI : LinearOrder C := linearOrderOfSTO WellOrderingRel
  let rows := (Finset.univ : Finset R).toList.map (fun i => rationalRow (A i))
  have mem (i : R) : rationalRow (A i) ∈ rows :=
    List.mem_map_of_mem (by simp : i ∈ (Finset.univ : Finset R).toList)
  let reduced := compress (Finset.univ : Finset C) rows w (fun i _ => wn i)
  let P := reduced.val.support
  let M : Matrix R P ℤ := fun i j => A i j.val
  let v (i : P) := reduced.val.weight i.val
  have as_sum (r : C → ℤ) (f : C → ℚ) :
      moment P (rationalRow r) f = ∑ i : P, (r i : ℚ)*f i :=
    (Finset.sum_attach P (fun i => (r i : ℚ)*f i)).symm
  have inj (v : P → ℚ) (hv : M.map (Int.castRingHom ℚ) *ᵥ v = 0) : v = 0 := by
    let fn (i : C) := if hi : i ∈ P then v ⟨i,hi⟩ else 0
    have zero := reduced.property.2 fn (by
      intro q hq
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
      rw [as_sum]
      have h := congrFun hv r
      simp only [Matrix.mulVec,Matrix.map_apply,dotProduct,Pi.zero_apply] at h
      simp only [fn,dite_eq_left (Subtype.property _)]
      exact h)
    funext j
    simpa only [fn,dite_eq_left j.property,Pi.zero_apply] using zero j.val j.property
  have ms : M.map (Int.castRingHom ℚ) *ᵥ v = fun i => (b i:ℚ) := by
    funext i
    change (∑ j : P, (A i j.val:ℚ)*reduced.val.weight j.val) = _
    rw [← as_sum,reduced.val.preserves _ (mem i)]
    exact congrFun sol i
  have bound := gram_solution_bounded K M (fun i j => ab i j.val) b bb inj v ms
  let m := Fintype.card R
  let k := P.card
  have rank : k ≤ m := by simpa [rows,k,P,m] using reduced.property.1
  have magn : k.factorial*(m*K^2)^k ≤ certificateBound m K := by
    apply Nat.mul_le_mul (Nat.factorial_le rank)
    exact (Nat.pow_le_pow_left (Nat.le_succ _) k).trans (Nat.pow_le_pow_right (Nat.succ_pos _) rank)
  simp only [Fintype.card_coe] at bound
  let D := (M.transpose*M).det.natAbs
  let x (i : C) := if i ∈ P then reduced.val.weight i else 0
  refine ⟨D,bound.1,bound.2.1.trans magn,x,?_,?_,?_⟩
  · intro j
    by_cases hj : j ∈ P
    · simpa only [x,ite_eq_left hj,Pi.zero_apply] using reduced.val.nonnegative j hj
    · simp [x,hj]
  · funext i
    change (∑ j, (A i j:ℚ)*x j) = _
    calc
      _ = ∑ j ∈ P, (A i j:ℚ)*x j := (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [x,hj])).symm
      _ = moment P (rationalRow (A i)) reduced.val.weight := Finset.sum_congr rfl fun j hj => by simp [x,hj,rationalRow]
      _ = _ := (reduced.val.preserves _ (mem i)).trans (congrFun sol i)
  · intro i
    by_cases hi : i ∈ P
    · obtain ⟨a,ab,eq⟩ := bound.2.2 (⟨i,hi⟩ : P)
      exact ⟨a,ab.trans (by exact_mod_cast magn),by simpa only [x,ite_eq_left hi] using eq⟩
    · exact ⟨0,by positivity,by simp [x,hi]⟩

private def slackMatrix {R C : Type*} [DecidableEq R] (A : Matrix R C ℤ) : Matrix R (C ⊕ R) ℤ
  | i,.inl j => A i j
  | i,.inr r => if i=r then 1 else 0

private theorem slack_row {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]
    (A : Matrix R C ℤ) (w : C ⊕ R → ℚ) (i : R) :
    ((slackMatrix A).map (Int.castRingHom ℚ) *ᵥ w) i =
      (A.map (Int.castRingHom ℚ) *ᵥ (fun j => w (.inl j))) i + w (.inr i) := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,slackMatrix,apply_ite,ite_mul]

theorem small_inequalities {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℤ) (b : R → ℤ) (K : ℕ) (kp : 1 ≤ K)
    (ab : ∀ i j, |A i j| ≤ (K:ℤ)) (bb : ∀ i, |b i| ≤ (K:ℤ))
    (w : C → ℚ) (wn : 0 ≤ w) (sol : A.map (Int.castRingHom ℚ) *ᵥ w ≤ fun i => (b i:ℚ)) :
    let H := certificateBound (Fintype.card R) K
    ∃ D : ℕ, 0 < D ∧ D ≤ H ∧ ∃ x : C → ℚ, 0 ≤ x ∧
      A.map (Int.castRingHom ℚ) *ᵥ x ≤ (fun i => (b i:ℚ)) ∧ ∀ j, ∃ a : ℤ,
        |a| ≤ (H:ℤ) ∧ (a:ℚ) = D*x j := by
  classical
  let v : C ⊕ R → ℚ := Sum.elim w (fun i => (b i : ℚ) - (A.map (Int.castRingHom ℚ) *ᵥ w) i)
  have vn : 0 ≤ v := by
    rintro (j|i)
    · exact wn j
    · exact sub_nonneg.mpr (sol i)
  have exactRows : (slackMatrix A).map (Int.castRingHom ℚ) *ᵥ v = fun i => (b i:ℚ) := by
    funext i
    rw [slack_row]
    change (A.map (Int.castRingHom ℚ) *ᵥ w) i + ((b i:ℚ)-(A.map (Int.castRingHom ℚ) *ᵥ w) i) = _
    ring
  obtain ⟨D,dp,bd,x,nn,eq,nums⟩ := small_equalities (slackMatrix A) b K (by
    rintro i (j|r)
    · exact ab i j
    · by_cases e : i=r
      · simpa [slackMatrix,e] using (show (1:ℤ) ≤ K by exact_mod_cast kp)
      · simp [slackMatrix,e]) bb v vn exactRows
  refine ⟨D,dp,bd,fun j => x (.inl j),fun j => nn (.inl j),?_,fun j => nums (.inl j)⟩
  intro i
  have h := congrFun eq i
  rw [slack_row] at h
  exact (le_add_of_nonneg_right (nn (.inr i))).trans_eq h

#print axioms certificate_bits
#print axioms small_inequalities
end KMeansLP
