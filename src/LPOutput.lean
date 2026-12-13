import LPMatrix
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace KMeansLP
open Matrix
open scoped BigOperators
variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]

/-- Assign all clients to a single available facility. -/
def oneSite (f : I) : Col J I → ℚ
  | .inl (_,i) => if i=f then 1 else 0
  | .inr i => if i=f then 1 else 0

theorem oneSite_feasible (f : I) (k : ℕ) (hk : 0<k) : A *ᵥ oneSite (J:=J) f ≤ rhs k := by
  intro r
  rcases r with j | (q | (u | (i | (p | i))))
  · change (A *ᵥ _) (service j) ≤ -1
    rw [row_service]; simp [x,oneSite]
  · change (A *ᵥ _) (link q.1 q.2) ≤ 0
    rw [row_link]; simp [x,y,oneSite]
  · cases u
    change (A *ᵥ _) budget ≤ _
    rw [row_budget]; simpa [y,oneSite,rhs] using (show (1:ℚ) ≤ k by exact_mod_cast hk)
  · change (A *ᵥ _) (upper i) ≤ 1
    rw [row_upper]; simp [y,oneSite]; split <;> norm_num
  · change (A *ᵥ _) (xLower p.1 p.2) ≤ 0
    rw [row_xLower]; simp [x,oneSite]; split <;> norm_num
  · change (A *ᵥ _) (yLower i) ≤ 0
    rw [row_yLower]; simp [y,oneSite]; split <;> norm_num

theorem no_ray (d : J → I → ℚ) (v : Col J I → ℚ) (ray : A *ᵥ v ≤ 0) : obj d ⬝ᵥ v ≠ 1 := by
  have n j i : 0 ≤ x v j i := by
    have h := ray (xLower j i)
    rw [row_xLower] at h
    change -x v j i ≤ 0 at h
    linarith
  have total := Finset.sum_nonneg (s := Finset.univ) fun j _ => Finset.sum_nonneg (s := Finset.univ)
    fun i _ => mul_nonneg (n j i) (sq_nonneg (d j i))
  rw [primal_value]
  linarith

theorem no_farkas {R C : Type*} [Fintype R] [Fintype C]
    {a : Matrix R C ℚ} {b : R → ℚ} {z : C → ℚ} {w : R → ℚ} (zok : a *ᵥ z ≤ b)
    (wn : 0 ≤ w) (kernel : a.transpose *ᵥ w = 0) : ¬ b ⬝ᵥ w < 0 := by
  have bound := dotProduct_le_dotProduct_of_nonneg_left zok wn
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,kernel,zero_dotProduct,dotProduct_comm w b] at bound
  exact not_lt_of_ge bound

/-- The other two outputs in a generic exact rational LP solver's
trichotomy are impossible for a feasible positive clustering budget. -/
theorem assignment_of_optimizer (d : J → I → ℚ) (k : ℕ) (hk : 0<k) (f : I)
    (solver :
      (∃ w : Row J I → ℚ, 0 ≤ w ∧ A.transpose *ᵥ w = 0 ∧ rhs k ⬝ᵥ w < 0) ∨
      (∃ (z : Col J I → ℚ) (w : Row J I → ℚ), A *ᵥ z ≤ rhs k ∧ 0 ≤ w ∧
        A.transpose *ᵥ w = obj d ∧ obj d ⬝ᵥ z = rhs k ⬝ᵥ w) ∨
      (∃ v : Col J I → ℚ, A *ᵥ v ≤ 0 ∧ obj d ⬝ᵥ v = 1)) : Nonempty (Assignment d k) := by
  rcases solver with ⟨w,wn,ker,neg⟩ | ⟨z,w,p,n,dual,eq⟩ | ⟨v,ray,one⟩
  · exact (no_farkas (oneSite_feasible f k hk) wn ker neg).elim
  · exact ⟨from_matrix d k z w p n dual eq⟩
  · exact (no_ray d v ray one).elim

#print axioms assignment_of_optimizer
end KMeansLP
