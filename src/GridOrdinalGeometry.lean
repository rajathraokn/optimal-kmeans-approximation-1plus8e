import GridNearestFormula
import ClaudeQueryInput
namespace KMeansLP.GridGeometry
open KMeansNearestGrid KMeansNearestPieces KMeansLP.QueryInput
open scoped BigOperators
noncomputable section

def enum {n : ℕ} (S : Finset (Fin n)) := S.orderIsoOfFin (k:=S.card) rfl

theorem ascending_eq {n : ℕ} (S : Finset (Fin n)) : ascending S = List.ofFn (enum S) := by
  apply List.SortedLT.eq_of_mem_iff S.attach.sortedLT_sort (List.sortedLT_ofFn_iff.mpr (enum S).strictMono)
  intro x
  simp only [Finset.mem_sort,Finset.mem_attach,List.mem_ofFn,true_iff]
  exact (enum S).surjective x

theorem map_enum {n : ℕ} {S : Finset (Fin n)} {α : Type*} (v : S → α) :
    (ascending S).map v = List.ofFn (fun j => v (enum S j)) := by
  rw [ascending_eq,List.map_ofFn]
  rfl

theorem earlier_enum {n : ℕ} (S : Finset (Fin n)) (p : Fin n → ℚ) (a b : Fin S.card) :
    earlier p (enum S a : Fin n) (enum S b) ↔
      earlier (fun i => p (enum S i)) a b := by
  have he : ((enum S a : S) : Fin n) < enum S b ↔ a < b := (enum S).lt_iff_lt
  simp only [earlier,he]

theorem prior_enum {n : ℕ} (S : Finset (Fin n)) (y p : Fin n → ℚ) (i : Fin S.card) :
    (∑ j ∈ S with earlier p j (enum S i), y j) =
      ∑ j : Fin S.card, if earlier (fun k => p (enum S k)) j i then y (enum S j) else 0 := by
  rw [Finset.sum_filter,←Finset.sum_coe_sort]
  rw [←Equiv.sum_comp (enum S).toEquiv]
  apply Finset.sum_congr rfl
  intro j _
  simp only [OrderIso.coe_toEquiv,earlier_enum]

theorem allocated_enum {n : ℕ} (S : Finset (Fin n)) (y p : Fin n → ℚ)
    (hy : ∀ i ∈ S,0 ≤ y i) (i : Fin S.card) :
    value S y p (enum S i) =
      min (y (enum S i)) (max 0 (1-∑ j : Fin S.card,
        if earlier (fun k => p (enum S k)) j i then y (enum S j) else 0)) := by
  rw [value_formula S y p _ (enum S i).property hy,prior_enum]

theorem cost_enum {n : ℕ} (S : Finset (Fin n)) (y p : Fin n → ℚ)
    (hy : ∀ i ∈ S,0 ≤ y i) (hm : 1 ≤ ∑ i ∈ S,y i) (hp : ∀ i ∈ S,0 ≤ p i) :
    unitCost S y p = ∑ i : Fin S.card, p (enum S i)*value S y p (enum S i) := by
  have hv := (allocation S y p hy hm hp).2.2.1.symm
  rw [←Finset.sum_coe_sort] at hv
  exact hv.trans ((Equiv.sum_comp (enum S).toEquiv _).symm)

#print axioms allocated_enum
#print axioms cost_enum
end
end KMeansLP.GridGeometry
