import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Prod

/-! The squared assignment relaxation in the free-variable matrix form
maximize cᵀz subject to Az ≤ b. Dual signs include genuine upper bounds
on facility openings as well as both nonnegativity constraints. -/
namespace KMeansLP
open scoped BigOperators
open Matrix
variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]

abbrev Col (J I : Type*) := (J × I) ⊕ I
abbrev Row (J I : Type*) := J ⊕ ((J × I) ⊕ (Unit ⊕ (I ⊕ ((J × I) ⊕ I))))

def service (j : J) : Row J I := .inl j
def link (j : J) (i : I) : Row J I := .inr (.inl (j,i))
def budget : Row J I := .inr (.inr (.inl ()))
def upper (i : I) : Row J I := .inr (.inr (.inr (.inl i)))
def xLower (j : J) (i : I) : Row J I := .inr (.inr (.inr (.inr (.inl (j,i)))))
def yLower (i : I) : Row J I := .inr (.inr (.inr (.inr (.inr i))))

def A : Matrix (Row J I) (Col J I) ℚ
  | .inl j, .inl (a,_) => if a=j then -1 else 0
  | .inl _, .inr _ => 0
  | .inr (.inl q), .inl p => if p=q then 1 else 0
  | .inr (.inl (_,i)), .inr f => if f=i then -1 else 0
  | .inr (.inr (.inl _)), .inl _ => 0
  | .inr (.inr (.inl _)), .inr _ => 1
  | .inr (.inr (.inr (.inl _))), .inl _ => 0
  | .inr (.inr (.inr (.inl i))), .inr f => if f=i then 1 else 0
  | .inr (.inr (.inr (.inr (.inl q)))), .inl p => if p=q then -1 else 0
  | .inr (.inr (.inr (.inr (.inl _)))), .inr _ => 0
  | .inr (.inr (.inr (.inr (.inr _)))), .inl _ => 0
  | .inr (.inr (.inr (.inr (.inr i)))), .inr f => if f=i then -1 else 0

def rhs (k : ℕ) : Row J I → ℚ
  | .inl _ => -1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => k
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 0

def obj (d : J → I → ℚ) : Col J I → ℚ
  | .inl (j,i) => -(d j i)^2
  | .inr _ => 0

def x (z : Col J I → ℚ) (j : J) (i : I) := z (.inl (j,i))
def y (z : Col J I → ℚ) (i : I) := z (.inr i)

theorem row_service (z : Col J I → ℚ) (j : J) : (A *ᵥ z) (service j) = -∑ i, x z j i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,service,A,x,ite_mul]
  rw [Finset.sum_comm]; simp

theorem row_link (z : Col J I → ℚ) (j : J) (i : I) :
    (A *ᵥ z) (link j i)=x z j i-y z i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,link,A,x,y,ite_mul,sub_eq_add_neg]

theorem row_budget (z : Col J I → ℚ) : (A *ᵥ z) budget = ∑ i, y z i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,budget,A,y]

theorem row_upper (z : Col J I → ℚ) (i : I) : (A *ᵥ z) (upper i) = y z i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,upper,A,y,ite_mul]

theorem row_xLower (z : Col J I → ℚ) (j : J) (i : I) : (A *ᵥ z) (xLower j i) = -x z j i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,xLower,A,x,ite_mul]

theorem row_yLower (z : Col J I → ℚ) (i : I) : (A *ᵥ z) (yLower i) = -y z i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,yLower,A,y,ite_mul]

theorem dual_x (w : Row J I → ℚ) (j : J) (i : I) :
    (A.transpose *ᵥ w) (.inl (j,i)) = -w (service j)+w (link j i)-w (xLower j i) := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,Matrix.transpose_apply,service,link,xLower,A,ite_mul,sub_eq_add_neg,add_assoc]

theorem dual_y (w : Row J I → ℚ) (i : I) : (A.transpose *ᵥ w) (.inr i) =
    -(∑ j, w (link j i))+w budget+w (upper i)-w (yLower i) := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,Matrix.transpose_apply,
    link,budget,upper,yLower,A,ite_mul,sub_eq_add_neg]
  ring

omit [DecidableEq J] [DecidableEq I] in
theorem primal_value (d : J → I → ℚ) (z : Col J I → ℚ) :
    obj d ⬝ᵥ z = -∑ j, ∑ i, x z j i * (d j i)^2 := by
  simp [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,obj,x,mul_comm]

omit [DecidableEq J] [DecidableEq I] in
theorem dual_value (k : ℕ) (w : Row J I → ℚ) :
    rhs k ⬝ᵥ w = -(∑ j, w (service j))+k*w budget+∑ i, w (upper i) := by
  simp [dotProduct,Fintype.sum_sum_type,rhs,service,budget,upper,add_assoc]

structure Assignment (d : J → I → ℚ) (k : ℕ) where
  assign : J → I → ℚ
  opening : I → ℚ
  α : J → ℚ
  μ : I → ℚ
  rent : ℚ
  unit : ∀ j, 1 ≤ ∑ i, assign j i
  linked : ∀ j i, 0 ≤ assign j i ∧ assign j i ≤ opening i
  boxed : ∀ i, 0 ≤ opening i ∧ opening i ≤ 1
  cap : ∑ i, opening i ≤ k
  dual_nonneg : 0 ≤ rent ∧ ∀ i, 0 ≤ μ i
  dual_feasible : ∀ i, (∑ j, max (α j-(d j i)^2) 0) ≤ rent+μ i
  value : (∑ j, ∑ i, assign j i*(d j i)^2) = (∑ j, α j)-k*rent-∑ i, μ i

def from_matrix (d : J → I → ℚ) (k : ℕ) (z : Col J I → ℚ) (w : Row J I → ℚ)
    (primal : A *ᵥ z ≤ rhs k) (wn : 0 ≤ w) (dual : A.transpose *ᵥ w = obj d)
    (equal : obj d ⬝ᵥ z = rhs k ⬝ᵥ w) : Assignment d k where
  assign := x z
  opening := y z
  α := fun j => w (service j)
  μ := fun i => w (upper i)
  rent := w budget
  unit j := by have h := primal (service j); rw [row_service] at h; change _ ≤ -1 at h; linarith
  linked j i := by
    have h := primal (link j i); rw [row_link] at h; change _ ≤ 0 at h
    have n := primal (xLower j i); rw [row_xLower] at n; change _ ≤ 0 at n
    exact ⟨by linarith,by linarith⟩
  boxed i := by
    have n := primal (yLower i); rw [row_yLower] at n; change _ ≤ 0 at n
    have h := primal (upper i); rw [row_upper] at h
    exact ⟨by linarith,h⟩
  cap := by have h := primal budget; rw [row_budget] at h; exact h
  dual_nonneg := ⟨wn budget,fun i => wn (upper i)⟩
  dual_feasible i := by
    have each j : max (w (service j)-(d j i)^2) 0 ≤ w (link j i) := by
      have h := congrFun dual (.inl (j,i)); rw [dual_x] at h
      change _ = -(d j i)^2 at h
      have n : 0 ≤ w (xLower j i) := wn _
      exact max_le (by linarith) (wn _)
    have h := congrFun dual (.inr i); rw [dual_y] at h
    change _ = 0 at h
    have n : 0 ≤ w (yLower i) := wn _
    exact (Finset.sum_le_sum (fun j _ => each j)).trans (by linarith)
  value := by rw [primal_value,dual_value] at equal; linarith

#print axioms from_matrix
end KMeansLP
