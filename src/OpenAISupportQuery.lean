import KMeansBoxReduction
import LPOracleSolve
import ScaledLPCertificate

namespace KMeansLP
open Matrix KMeansPivot KMeansBoxQuery
open scoped BigOperators

private abbrev InputRow (n : ℕ) := (Fin n → ℤ) × ℤ
private def masked {n : ℕ} (S : Finset (Fin n)) (a : Fin n → ℤ) (j : Fin n) :=
  if j ∈ S then a j else 0

/-- Two inequalities encode each supported equality. The final rows impose nonnegativity. -/
private def supportRows {R : Type*} {n : ℕ} (ids : List R) (a : R → Fin n → ℤ)
    (b : R → ℤ) (S : Finset (Fin n)) : List (InputRow n) :=
  ids.map (fun i => (masked S (a i), b i)) ++
  ids.map (fun i => (fun j => -masked S (a i) j, -b i)) ++
  List.ofFn (fun j : Fin n => (fun t => if t = j then -1 else 0, 0))

private def holdsRow {n : ℕ} (x : Fin n → ℚ) (r : InputRow n) :=
  (∑ j, (r.1 j : ℚ)*x j) ≤ (r.2 : ℚ)

private theorem masked_sum {n : ℕ} (S : Finset (Fin n)) (a : Fin n → ℤ) (x : Fin n → ℚ) :
    (∑ j, (masked S a j : ℚ)*x j) = moment S (fun j => (a j : ℚ)) x := by
  classical
  simp [masked,moment,ite_mul]

private theorem rows_correct {R : Type*} {n : ℕ} (ids : List R) (a : R → Fin n → ℤ)
    (b : R → ℤ) (S : Finset (Fin n)) (x : Fin n → ℚ) :
    (∀ row ∈ supportRows ids a b S, holdsRow x row) ↔
      (∀ j, 0 ≤ x j) ∧ ∀ i ∈ ids, moment S (fun j => (a i j : ℚ)) x = (b i : ℚ) := by
  let pos (i : R) : InputRow n := (masked S (a i), b i)
  let neg (i : R) : InputRow n := (fun j => -masked S (a i) j, -b i)
  let unit (j : Fin n) : InputRow n := (fun t => if t=j then -1 else 0, 0)
  have pe (i) : holdsRow x (pos i) ↔ moment S (fun j => (a i j : ℚ)) x ≤ b i := by
    simp only [holdsRow,pos,masked_sum]
  have ne (i) : holdsRow x (neg i) ↔ (b i : ℚ) ≤ moment S (fun j => (a i j : ℚ)) x := by
    simp only [holdsRow,neg,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff,masked_sum]
  have ue (j) : holdsRow x (unit j) ↔ 0 ≤ x j := by simp [holdsRow,unit,ite_mul]
  change (∀ r ∈ (ids.map pos ++ ids.map neg ++ List.ofFn unit), holdsRow x r) ↔ _
  constructor
  · intro rows
    refine ⟨fun j => (ue j).mp (rows _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))), ?_⟩
    intro i hi
    exact le_antisymm ((pe i).mp (rows _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hi)))))
      ((ne i).mp (rows _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hi)))))
  · rintro ⟨hn,eq⟩ r hr
    simp only [List.mem_append,List.mem_map,List.mem_ofFn] at hr
    rcases hr with (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨j,rfl⟩
    · exact (pe i).mpr (eq i hi).le
    · exact (ne i).mpr (eq i hi).ge
    · exact (ue j).mpr (hn j)

private theorem rows_cap {R : Type*} {n : ℕ} (ids : List R) (a : R → Fin n → ℤ)
    (b : R → ℤ) (S : Finset (Fin n)) (K : ℕ) (kp : 1 ≤ K)
    (ab : ∀ i ∈ ids, ∀ j, |a i j| ≤ (K : ℤ)) (bb : ∀ i ∈ ids, |b i| ≤ (K : ℤ)) :
    ∀ r ∈ supportRows ids a b S, (∀ j, |r.1 j| ≤ (K : ℤ)) ∧ |r.2| ≤ (K : ℤ) := by
  intro r hr
  simp only [supportRows, List.mem_append, List.mem_map, List.mem_ofFn] at hr
  have maskCap (i) (hi : i ∈ ids) (j) : |masked S (a i) j| ≤ (K : ℤ) := by
    by_cases hj : j ∈ S <;> simp [masked,hj,ab i hi j]
  rcases hr with (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨j,rfl⟩
  · exact ⟨maskCap i hi,bb i hi⟩
  · simpa only [abs_neg] using And.intro (maskCap i hi) (bb i hi)
  · refine ⟨fun t => ?_, by simp⟩
    by_cases e : t = j
    · simpa [e] using (show (1 : ℤ) ≤ K by exact_mod_cast kp)
    · simp [e]

def supportBoxQuestion {R : Type*} {n : ℕ} (ids : List R) (a : R → Fin n → ℤ)
    (b : R → ℤ) (K : ℕ) (S : Finset (Fin n)) : Question :=
  let rows := supportRows ids a b S
  feasibilityQuestion (fun i : Fin rows.length => (rows.get i).1) (fun i => (rows.get i).2) K

theorem supportBoxQuestion_rows {R : Type*} {n : ℕ} (ids : List R) (a : R → Fin n → ℤ)
    (b : R → ℤ) (K : ℕ) (S : Finset (Fin n)) :
    (supportBoxQuestion ids a b K S).rows = 2*ids.length+n := by
  simp [supportBoxQuestion, feasibilityQuestion, supportRows, two_mul, Nat.add_assoc]

theorem supportBoxQuestion_bound {R : Type*} {n : ℕ} (ids : List R) (a : R → Fin n → ℤ)
    (b : R → ℤ) (K L : ℕ) (S : Finset (Fin n)) (cap : K ≤ 2^L) :
    let m := 2*ids.length+n
    (supportBoxQuestion ids a b K S).bound ≤ 2^(m*(2*m+2*L+1)) := by
  change certificateBound (supportRows ids a b S).length K ≤ _
  rw [show (supportRows ids a b S).length = 2*ids.length+n by simp [supportRows,two_mul,Nat.add_assoc]]
  exact certificate_bits _ _ _ cap

/-- The box decision asks exactly the support-feasibility question used by the local basis search. -/
theorem supportBoxQuestion_correct {R : Type*} {n : ℕ} (ids : List R) (a : R → Fin n → ℤ)
    (b : R → ℤ) (S : Finset (Fin n)) (K : ℕ) (kp : 1 ≤ K)
    (ab : ∀ i ∈ ids, ∀ j, |a i j| ≤ (K : ℤ)) (bb : ∀ i ∈ ids, |b i| ≤ (K : ℤ)) :
    (supportBoxQuestion ids a b K S).HasWitness ↔
      SupportFeasible ids (fun i j => (a i j : ℚ)) (fun i => (b i : ℚ)) S := by
  classical
  let rows := supportRows ids a b S
  let A : Matrix (Fin rows.length) (Fin n) ℤ := fun i => (rows.get i).1
  let rhs (i : Fin rows.length) := (rows.get i).2
  have cap (i : Fin rows.length) := rows_cap ids a b S K kp ab bb _ (rows.get_mem i)
  change (feasibilityQuestion A rhs K).HasWitness ↔ _
  rw [feasibilityQuestion_correct A rhs K kp (fun i => (cap i).1) (fun i => (cap i).2)]
  have allRows (x : Fin n → ℚ) :
      A.map (Int.castRingHom ℚ) *ᵥ x ≤ (fun i => (rhs i : ℚ)) ↔ ∀ r ∈ rows, holdsRow x r := by
    constructor
    · intro h r hr
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
      exact h i
    · intro h i
      exact h _ (rows.get_mem i)
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨nn,eq⟩ := (rows_correct ids a b S x).mp ((allRows x).mp h)
    exact ⟨x,fun j _ => nn j,eq⟩
  · rintro ⟨w,nn,eq⟩
    let x (j : Fin n) := if j ∈ S then w j else 0
    refine ⟨x,(allRows x).mpr ((rows_correct ids a b S x).mpr ⟨?_,?_⟩)⟩
    · intro j
      by_cases hj : j ∈ S <;> simp [x,hj,nn]
    · intro i hi
      refine Eq.trans (Finset.sum_congr rfl ?_) (eq i hi)
      intro j hj
      simp [x,hj]

/-- Use the common positive denominator supplied by the assignment-certificate proof. -/
def scaledEntry (Q : ℕ) (u : ℚ) : ℤ := ((Q:ℚ)*u).num

private theorem scaledEntry_spec {Q K : ℕ} {u : ℚ} (h : Scaled Q K u) :
    |scaledEntry Q u| ≤ (K : ℤ) ∧ (scaledEntry Q u : ℚ) = Q*u := by
  obtain ⟨z,cap,eq⟩ := h
  simp only [scaledEntry,← eq,Rat.num_intCast]
  exact ⟨cap,True.intro⟩

def scaledSupportQuestion {R : Type*} {n : ℕ} (ids : List R) (A : R → Fin n → ℚ) (b : R → ℚ)
    (Q K : ℕ) (S : Finset (Fin n)) : Question :=
  supportBoxQuestion ids (fun i j => scaledEntry Q (A i j)) (fun i => scaledEntry Q (b i)) K S

/-- Actual integer fields in the boxed machine query obey the supplied coefficient bound. -/
theorem scaledSupportQuestion_entries {R : Type*} {n : ℕ} (ids : List R) (A : R → Fin n → ℚ)
    (b : R → ℚ) (S : Finset (Fin n)) {Q K : ℕ} (kp : 1 ≤ K)
    (ab : ∀ i ∈ ids, ∀ j, Scaled Q K (A i j)) (bb : ∀ i ∈ ids, Scaled Q K (b i)) :
    let q := scaledSupportQuestion ids A b Q K S
    ∀ i, (∀ j, (q.coeff i j).natAbs ≤ K) ∧ (q.rhs i).natAbs ≤ K := by
  let a := fun i j => scaledEntry Q (A i j)
  let rhs := fun i => scaledEntry Q (b i)
  let rows := supportRows ids a rhs S
  have cap (i : Fin rows.length) := rows_cap ids a rhs S K kp
    (fun i hi j => (scaledEntry_spec (ab i hi j)).1)
    (fun i hi => (scaledEntry_spec (bb i hi)).1) _ (rows.get_mem i)
  have toNat (z : ℤ) (h : |z| ≤ (K : ℤ)) : z.natAbs ≤ K := by
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  exact fun i => ⟨fun j => toNat _ ((cap i).1 j), toNat _ (cap i).2⟩

/-- Recover the original equations for the particular vector returned by the solver. -/
theorem scaledSupportQuestion_solution {R : Type*} {n : ℕ} (ids : List R)
    (A : R → Fin n → ℚ) (b : R → ℚ) (S : Finset (Fin n)) {Q K : ℕ} (qp : 0 < Q)
    (ab : ∀ i ∈ ids, ∀ j, Scaled Q K (A i j)) (bb : ∀ i ∈ ids, Scaled Q K (b i))
    (x : Fin n → ℚ)
    (hx : let q := scaledSupportQuestion ids A b Q K S
          ∀ i, (∑ j, (q.coeff i j : ℚ) * x j) ≤ (q.rhs i : ℚ)) :
    (∀ j, 0 ≤ x j) ∧ ∀ i ∈ ids, moment S (A i) x = b i := by
  let a := fun i j => scaledEntry Q (A i j)
  let rhs := fun i => scaledEntry Q (b i)
  have rows : ∀ r ∈ supportRows ids a rhs S, holdsRow x r := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact hx i
  obtain ⟨nn,eq⟩ := (rows_correct ids a rhs S x).mp rows
  refine ⟨nn, fun i hi => ?_⟩
  have pos : (0 : ℚ) < Q := by exact_mod_cast qp
  apply mul_left_cancel₀ pos.ne'
  rw [← (scaledEntry_spec (bb i hi)).2, ← eq i hi]
  unfold moment
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    dsimp only [a]
    rw [(scaledEntry_spec (ab i hi j)).2,mul_assoc]

#print axioms scaledSupportQuestion_solution

theorem scaledSupportQuestion_correct {R : Type*} {n : ℕ} (ids : List R)
    (A : R → Fin n → ℚ) (b : R → ℚ) (S : Finset (Fin n)) {Q K : ℕ} (qp : 0 < Q) (kp : 1 ≤ K)
    (ab : ∀ i ∈ ids, ∀ j, Scaled Q K (A i j)) (bb : ∀ i ∈ ids, Scaled Q K (b i)) :
    (scaledSupportQuestion ids A b Q K S).HasWitness ↔ SupportFeasible ids A b S := by
  unfold scaledSupportQuestion
  rw [supportBoxQuestion_correct _ _ _ _ _ kp (fun i hi j => (scaledEntry_spec (ab i hi j)).1)
    (fun i hi => (scaledEntry_spec (bb i hi)).1)]
  have row (x : Fin n → ℚ) (i) (hi : i ∈ ids) :
      moment S (fun j => (scaledEntry Q (A i j) : ℚ)) x = (Q:ℚ) * moment S (A i) x := by
    unfold moment
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp only; rw [(scaledEntry_spec (ab i hi j)).2,mul_assoc]
  have pos : (0:ℚ) < Q := by exact_mod_cast qp
  constructor
  · rintro ⟨w,nn,eq⟩
    refine ⟨w,nn,fun i hi => ?_⟩
    have e := eq i hi
    dsimp only at e
    rw [row w i hi,(scaledEntry_spec (bb i hi)).2] at e
    exact mul_left_cancel₀ pos.ne' e
  · rintro ⟨w,nn,eq⟩
    exact ⟨w,nn,fun i hi => by dsimp only; rw [row w i hi,(scaledEntry_spec (bb i hi)).2,eq i hi]⟩

/-- Plug any implementation of the common box-query contract into the existing solver. -/
theorem solveWithBoxQueries {R : Type*} {n : ℕ} (ids : List R) (A : R → Fin n → ℚ) (b : R → ℚ)
    (answer : Question → Bool) (correct : ∀ z, answer z = true ↔ z.HasWitness)
    {Q K : ℕ} (qp : 0 < Q) (kp : 1 ≤ K)
    (ab : ∀ i ∈ ids, ∀ j, Scaled Q K (A i j)) (bb : ∀ i ∈ ids, Scaled Q K (b i))
    (S : Finset (Fin n)) (feasible : SupportFeasible ids A b S) :
    ∃ x, solveWithQueries ids A b (fun T => answer (scaledSupportQuestion ids A b Q K T)) S = some x ∧
      (∀ j, 0 ≤ x j) ∧ (∀ j ∉ S, x j = 0) ∧ ∀ i ∈ ids, moment S (A i) x = b i :=
  solveWithQueries_correct ids A b _ (fun T =>
    (correct _).trans (scaledSupportQuestion_correct ids A b T qp kp ab bb)) S feasible

#print axioms scaledSupportQuestion_entries
#print axioms scaledSupportQuestion_correct
#print axioms solveWithBoxQueries
#print axioms supportBoxQuestion_correct
end KMeansLP
