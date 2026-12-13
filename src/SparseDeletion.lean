import LocalReplacement

/-! Claim A.6 of Byrka et al. for squared distances, ξ = 1/3 and δ = 1/12.
The estimate uses an actual deletion and a fixed tie-breaking assignment. -/
namespace KMeansBudget
open scoped BigOperators Classical
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

def backup (T : Finset X) (i : X) :=
  if h : (T.erase i).Nonempty then nearest (T.erase i) h i else i

def isolation (T : Finset X) (i : X) := dist i (backup T i)

theorem isolation_le (T : Finset X) {i j : X} (hj : j ∈ T) (hne : j ≠ i) :
    isolation T i ≤ dist i j := by
  have hm := Finset.mem_erase.mpr ⟨hne,hj⟩
  have hn : (T.erase i).Nonempty := ⟨j,hm⟩
  simp only [isolation, backup, dif_pos hn]
  exact radius_le _ _ _ _ hm

def assignedCost (C T : Finset X) (hT : T.Nonempty) (i : X) :=
  ∑ j ∈ C, if nearest T hT j = i then (radius T hT j)^2 else 0

/-- Reroute the clients of one undetermined facility to its actual backup.
The density bound is needed only for that facility. -/
theorem deletion_cost (C T O : Finset X) (hT : T.Nonempty) (hO : O.Nonempty)
    (i : X) (he : (T.erase i).Nonempty) (A : ℝ)
    (sparse : (2*radius O hO i/3)^2*(clientsNear C i (radius O hO i)).card ≤ A)
    (undetermined : isolation T i ≤ 12*radius O hO i) :
    squaredCost C (T.erase i) he ≤ squaredCost C T hT+5184*(A+assignedCost C T hT i) := by
  classical
  let r := radius O hO i
  let L := isolation T i
  let N := clientsNear C i r
  let v := (2*r/3)^2
  have bk : backup T i ∈ T.erase i := by
    simp only [backup,dif_pos he]; exact nearest_mem _ _ _
  have estimate j (hj : j ∈ C) :
      radius (T.erase i) he j ^ 2 ≤ radius T hT j ^ 2+
        5184*((if j ∈ N then v else 0)+(if nearest T hT j=i then radius T hT j ^ 2 else 0)) := by
    by_cases serve : nearest T hT j=i
    · have old : radius T hT j=dist i j := by simp [radius,serve,dist_comm i j]
      have reroute := (radius_le _ he _ _ bk).trans (dist_triangle j i (backup T i))
      change radius (T.erase i) he j ≤ dist j i+L at reroute
      rw [dist_comm j i] at reroute
      have u : L ≤ 12*r := undetermined
      by_cases near : dist i j < L/36
      · have member : j ∈ N := Finset.mem_filter.mpr ⟨hj,by linarith⟩
        have hdist : radius (T.erase i) he j ≤ 72*(2*r/3) := by
          linarith [show 0 ≤ r from dist_nonneg,show 0 ≤ L from dist_nonneg]
        have square := pow_le_pow_left₀ (show 0 ≤ radius (T.erase i) he j from dist_nonneg) hdist 2
        simp only [if_pos member,if_pos serve,v]
        nlinarith only [square,sq_nonneg (radius T hT j)]
      · have hdist : radius (T.erase i) he j ≤ 72*dist i j := by
          linarith [dist_nonneg (x := i) (y := j)]
        have square := pow_le_pow_left₀ (show 0 ≤ radius (T.erase i) he j from dist_nonneg) hdist 2
        have epos : 0 ≤ (if j ∈ N then v else 0) := by
          by_cases mem : j ∈ N <;> simp [mem,v,sq_nonneg]
        rw [if_pos serve,old]
        nlinarith only [square,epos,sq_nonneg (dist i j)]
    · have carry := radius_le (T.erase i) he j _ (Finset.mem_erase.mpr ⟨serve,nearest_mem T hT j⟩)
      change radius (T.erase i) he j ≤ radius T hT j at carry
      have square := pow_le_pow_left₀ (show 0 ≤ radius (T.erase i) he j from dist_nonneg) carry 2
      have epos : 0 ≤ (if j ∈ N then v else 0) := by
          by_cases mem : j ∈ N <;> simp [mem,v,sq_nonneg]
      rw [if_neg serve]; linarith
  have Ns : N ⊆ C := fun _ h => (Finset.mem_filter.mp h).1
  have filter : C.filter (fun j => j ∈ N) = N := by ext j; simp; exact fun h => Ns h
  have mass : (∑ j ∈ C, if j ∈ N then v else 0) ≤ A := by
    rw [← Finset.sum_filter,filter]
    simpa [N,v,r,mul_comm] using sparse
  have sum := Finset.sum_le_sum estimate
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at sum
  change squaredCost C (T.erase i) he ≤ squaredCost C T hT +
    5184*((∑ j ∈ C, if j ∈ N then v else 0)+assignedCost C T hT i) at sum
  linarith

def determinedSet (T O : Finset X) (hO : O.Nonempty) :=
  T.filter (fun i => 12*radius O hO i < isolation T i)

/-- If every possible deletion is too expensive, there are at most t
undetermined facilities. Includes the zero-cost case and tied clients. -/
theorem few_undetermined (C T O : Finset X) (hT : T.Nonempty) (hO : O.Nonempty)
    (t : ℕ) (ht : 0 < t) (A B : ℝ)
    (sparse : ∀ i ∈ T, (2*radius O hO i/3)^2*(clientsNear C i (radius O hO i)).card ≤ A)
    (erasable : ∀ i ∈ T, (T.erase i).Nonempty)
    (stuck : ∀ i (hi : i ∈ T), squaredCost C T hT+B < squaredCost C (T.erase i) (erasable i hi))
    (threshold : 5184*(A+squaredCost C T hT/t) ≤ B) :
    (T \ determinedSet T O hO).card ≤ t := by
  classical
  let U := T \ determinedSet T O hO
  have us : U ⊆ T := Finset.sdiff_subset
  let con := assignedCost C T hT
  let cost := squaredCost C T hT
  have nonneg i : 0 ≤ con i := by
    apply Finset.sum_nonneg; intro j _; split <;> positivity
  have cpos : 0 ≤ cost := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sumT : (∑ i ∈ T, con i) = cost := by
    unfold con assignedCost
    simp_rw [← Finset.sum_filter]
    exact Finset.sum_fiberwise_of_maps_to (fun j _ => nearest_mem T hT j) _
  have total : (∑ i ∈ U, con i) ≤ cost := (Finset.sum_le_sum_of_subset_of_nonneg us
    (fun i _ _ => nonneg i)).trans_eq sumT
  have large i (hi : i ∈ U) : cost/t < con i := by
    have nd : isolation T i ≤ 12*radius O hO i := by
      by_contra! h
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨us hi,h⟩)
    have d := deletion_cost C T O hT hO i (erasable i (us hi)) A (sparse i (us hi)) nd
    have strict := stuck i (us hi)
    change squaredCost C (T.erase i) _ ≤ cost+5184*(A+con i) at d
    change cost+B < squaredCost C (T.erase i) _ at strict
    change 5184*(A+cost/t) ≤ B at threshold
    linarith
  change U.card ≤ t
  by_contra! larger
  have hn : U.Nonempty := Finset.card_pos.mp (by omega)
  have summ := (Finset.sum_lt_sum_of_nonempty hn large).trans_le total
  simp only [Finset.sum_const,nsmul_eq_mul] at summ
  have tpos : (0:ℝ) < t := by exact_mod_cast ht
  have ge : (t:ℝ) ≤ U.card := by exact_mod_cast larger.le
  rw [← mul_div_assoc] at summ
  have bad := (div_lt_iff₀ tpos).mp summ
  linarith only [bad,mul_le_mul_of_nonneg_right ge cpos,mul_comm cost (t:ℝ)]

#print axioms deletion_cost
#print axioms few_undetermined
end
end KMeansBudget
