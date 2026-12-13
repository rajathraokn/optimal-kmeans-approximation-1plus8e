import LPOutput

namespace KMeansLP
open Matrix
open scoped BigOperators

/-- Primal infeasibility, optimal primal/dual vectors, or an improving recession direction. -/
def Result {R C : Type*} [Fintype R] [Fintype C] (a : Matrix R C ℚ) (b : R → ℚ) (c : C → ℚ) : Prop :=
  (∃ w, 0 ≤ w ∧ a.transpose *ᵥ w = 0 ∧ b ⬝ᵥ w < 0) ∨
  (∃ z w, a *ᵥ z ≤ b ∧ 0 ≤ w ∧ a.transpose *ᵥ w = c ∧ c ⬝ᵥ z = b ⬝ᵥ w) ∨
  (∃ v, a *ᵥ v ≤ 0 ∧ c ⬝ᵥ v = 1)

private theorem dot {U V : Type*} [Fintype U] [Fintype V] (e : U ≃ V) (x : U → ℚ) (v : V → ℚ) :
      x ⬝ᵥ (v ∘ e) = (x ∘ e.symm) ⬝ᵥ v := by
  simpa [dotProduct,Function.comp_def] using e.sum_comp (fun j => x (e.symm j)*v j)

/-- Pulling a dot product and matrix product back along finite bijections
preserves the optimizer's returned certificates. -/
theorem reindex_result {R C R' C' : Type*} [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (r : R ≃ R') (s : C ≃ C') (a : Matrix R C ℚ) (b : R → ℚ) (c : C → ℚ)
    (h : Result (a.submatrix r.symm s.symm) (b ∘ r.symm) (c ∘ s.symm)) : Result a b c := by
  let m := a.submatrix r.symm s.symm
  have mv (z : C' → ℚ) (i : R) : (a *ᵥ (z ∘ s)) i = (m *ᵥ z) (r i) := by
    simpa [m,mulVec,dotProduct,submatrix,Function.comp_def] using s.sum_comp
      (fun j => a i (s.symm j)*z j)
  have mt (w : R' → ℚ) (j : C) : (a.transpose *ᵥ (w ∘ r)) j = (m.transpose *ᵥ w) (s j) := by
    simpa [m,mulVec,dotProduct,submatrix,transpose_apply,Function.comp_def] using r.sum_comp
      (fun i => a (r.symm i) j*w i)
  unfold Result at h ⊢
  rcases h with ⟨w,n,k,d⟩ | ⟨z,w,p,n,k,e⟩ | ⟨v,p,e⟩
  · exact Or.inl ⟨w ∘ r,fun i => n (r i),funext fun j => (mt w j).trans (congrFun k (s j)),
      by rw [dot r b w]; exact d⟩
  · refine Or.inr (Or.inl ⟨z ∘ s,w ∘ r,?_,fun i => n (r i),?_,?_⟩)
    · intro i
      rw [mv]
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using p (r i)
    · funext j
      simpa [Function.comp_def] using (mt w j).trans (congrFun k (s j))
    · exact (dot s c z).trans (e.trans (dot r b w).symm)
  · exact Or.inr (Or.inr ⟨v ∘ s,fun i => (mv v i).le.trans (p (r i)),(dot s c v).trans e⟩)

theorem assignment_from_fin_solver {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
    (d : J → I → ℚ) (k : ℕ) (hk : 0<k) (f : I)
    (solver : ∀ (m n : ℕ), 0<m → 0<n → ∀ (a : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
      (c : Fin n → ℚ), Result a b c) : Nonempty (Assignment d k) := by
  let r := Fintype.equivFin (Row J I)
  let s := Fintype.equivFin (Col J I)
  have m : 0 < Fintype.card (Row J I) := Fintype.card_pos_iff.mpr ⟨budget⟩
  have n : 0 < Fintype.card (Col J I) := Fintype.card_pos_iff.mpr ⟨.inr f⟩
  apply assignment_of_optimizer d k hk f
  apply reindex_result r s
  exact solver _ _ m n _ _ _

#print axioms assignment_from_fin_solver
end KMeansLP
