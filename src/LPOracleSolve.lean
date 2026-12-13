import LPSupportSearch
import Mathlib.Algebra.BigOperators.Option

namespace KMeansLP
open KMeansPivot
open scoped BigOperators

private def augmented {R C : Type*} (A : R → C → ℚ) (b : R → ℚ) (i : R) : Option C → ℚ
  | none => b i
  | some j => A i j

private theorem extended_row {R C : Type*} (A : R → C → ℚ) (b : R → ℚ)
    (S : Finset C) (i : R) (v : Option C → ℚ) :
    moment (Finset.insertNone S) (augmented A b i) v =
    b i*v none + moment S (A i) (fun j => v (some j)) := by
  simp only [moment,Finset.sum_insertNone,augmented]

/-- Classifying the columns together with the right-hand side returns a
linear relation. Its last coordinate recovers the unique solution on the
given independent support. -/
def recoverBasis {R C : Type*} [LinearOrder C] (ids : List R) (A : R → C → ℚ) (b : R → ℚ)
    (S : Finset C) : Option (C → ℚ) :=
  letI : LinearOrder (Option C) := inferInstanceAs (LinearOrder (WithBot C))
  match classify (ids.map (augmented A b)) (Finset.insertNone S) with
  | .independent .. => none
  | .dependent z => some fun j => if j ∈ S then -z.coeff (some j)/z.coeff none else 0

theorem recoverBasis_eq {R C : Type*} [LinearOrder C] (ids : List R) (A : R → C → ℚ)
    (b : R → ℚ) (S : Finset C) (ind : Independent S (ids.map A))
    (w : C → ℚ) (eq : ∀ i ∈ ids, moment S (A i) w = b i) :
    recoverBasis ids A b S = some (fun j => if j ∈ S then w j else 0) := by
  letI : LinearOrder (Option C) := inferInstanceAs (LinearOrder (WithBot C))
  rw [recoverBasis]
  split
  · rename_i ind' _h
    let h : Option C → ℚ := fun j => j.elim (-1) w
    have zero : ∀ r ∈ ids.map (augmented A b), moment (Finset.insertNone S) r h = 0 := by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
      rw [extended_row]
      change b i*(-1)+moment S (A i) w = 0
      rw [eq i hi]; ring
    have bad : (-1:ℚ) = 0 := ind' h zero none Finset.none_mem_insertNone
    norm_num at bad
  · rename_i z _h
    let u : C → ℚ := fun j => z.coeff (some j)+z.coeff none*w j
    have zero : ∀ r ∈ ids.map A, moment S r u = 0 := by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
      have rel := z.vanishes _ (List.mem_map_of_mem hi)
      rw [extended_row] at rel
      calc
        _ = moment S (A i) (fun j => z.coeff (some j)) + z.coeff none*moment S (A i) w := by
          simp only [moment,u,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [eq i hi]; linarith
    have bound (j) (hj : j ∈ S) : z.coeff (some j)+z.coeff none*w j = 0 := ind u zero j hj
    have nz : z.coeff none ≠ 0 := by
      intro h
      apply z.nonzero
      cases hw : z.witness with
      | none => exact h
      | some j =>
        have mem := z.mem
        rw [hw] at mem
        simpa [h] using bound j (Finset.some_mem_insertNone.mp mem)
    congr 1
    funext j
    by_cases hj : j ∈ S
    · simp only [if_pos hj]
      apply (div_eq_iff nz).mpr
      linarith [bound j hj, mul_comm (z.coeff none) (w j)]
    · simp [hj]

/-- Construct an exact nonnegative solution using one feasibility query per
input column and one augmented Gaussian classification. -/
def solveWithQueries {R C : Type*} [LinearOrder C] (ids : List R) (A : R → C → ℚ)
    (b : R → ℚ) (q : Finset C → Bool) (S : Finset C) : Option (C → ℚ) :=
  recoverBasis ids A b (pruneSupport q (S.sort (· ≤ ·)) S)

theorem solveWithQueries_correct {R C : Type*} [LinearOrder C] (ids : List R)
    (A : R → C → ℚ) (b : R → ℚ) (q : Finset C → Bool)
    (reflect : ∀ T, q T=true ↔ SupportFeasible ids A b T) (S : Finset C) (feas : SupportFeasible ids A b S) :
    ∃ x, solveWithQueries ids A b q S = some x ∧ (∀ j, 0 ≤ x j) ∧ (∀ j ∉ S, x j=0) ∧
      ∀ i ∈ ids, moment S (A i) x = b i := by
  let T := pruneSupport q (S.sort (· ≤ ·)) S
  obtain ⟨⟨w,nn,eq⟩,ts,_,ind⟩ := prune_independent ids A b q reflect S feas
  change ∀ j ∈ T, 0 ≤ w j at nn
  change T ⊆ S at ts
  let x (j : C) := if j ∈ T then w j else 0
  refine ⟨x,recoverBasis_eq ids A b T ind w eq,?_,?_,?_⟩
  · intro j
    by_cases hj : j ∈ T <;> simp [x,hj,nn j]
  · intro j hj
    have out : j ∉ T := fun h => hj (ts h)
    simp [x,out]
  · intro i hi
    change ∑ j ∈ S, A i j*x j = _
    rw [← Finset.sum_subset ts (fun j _ h => by simp [x,h])]
    exact (Finset.sum_congr rfl (fun j hj => by simp [x,hj])).trans (eq i hi)

#print axioms recoverBasis_eq
#print axioms solveWithQueries_correct
end KMeansLP
