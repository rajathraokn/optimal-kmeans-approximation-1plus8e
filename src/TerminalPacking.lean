import SparseRestriction

/-! The global greedy terminal packing in (12). Client neighborhoods
that meet even one copy of an integral group are assigned to that group's
open center before packing the remaining neighborhoods. This separation
is needed for the copy-count bound. -/
namespace KMeansCompletion
open scoped BigOperators Classical
noncomputable section

/-- If an outside source erases an original identity at its first removal,
the Δ still-alive originals cannot all have unit incoming probability.
This forces a radius bound from (10b) and yields the 5R backup. -/
theorem first_removal_backup {X : Type*} [PseudoMetricSpace X]
    (F S : Finset I) (Δ : ℕ) (loc : I → X) (j : X) (i h : I)
    (R N τ : ℝ) (q : I → ℝ) (sub : S ⊆ F) (size : S.card=Δ)
    (target : i ∈ S) (source : h ∈ F) (positive : 0 < q h)
    (rad : ∀ s ∈ S, dist j (loc s) ≤ R)
    (range : ∀ f ∈ F, 0 ≤ q f ∧ q f ≤ 1) (total : ∑ f ∈ F, q f=Δ)
    (Npos : 0 ≤ N) (tpos : 0 ≤ τ) (tmax : τ ≤ 1/2)
    (rule : ∀ f ∈ F, (q f<1 → N*(1-τ*q f) ≤ dist (loc i) (loc f)) ∧
                         (0<q f → dist (loc i) (loc f) ≤ N*(1-τ*q f))) :
    dist j (loc h) ≤ 5*R := by
  have rpos := (dist_nonneg (x:=j) (y:=loc i)).trans (rad i target)
  by_cases inside : h ∈ S
  · linarith only [rad h inside,rpos]
  have deficit : ∃ t ∈ S, q t<1 := by
    by_contra! no
    have mass : (∑ t ∈ S, q t)=(Δ:ℝ) := by
      rw [Finset.sum_congr rfl (fun t ht => le_antisymm (range t (sub ht)).2 (no t ht))]
      simp [size]
    have lower := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset source sub)
      (fun t ht _ => (range t ht).1)
    rw [Finset.sum_insert inside,mass,total] at lower
    linarith
  obtain ⟨t,tS,small⟩ := deficit
  have pair := dist_triangle (loc i) j (loc t)
  rw [dist_comm (loc i) j] at pair
  have tbound : τ*q t ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left (range t (sub tS)).2 tpos
    linarith
  have lim := (rule t (sub tS)).1 small
  have cap : N ≤ 4*R := by
    nlinarith only [lim,mul_le_mul_of_nonneg_left tbound Npos,pair,rad i target,rad t tS]
  have reach := (rule h source).2 positive
  have tr := dist_triangle j (loc i) (loc h)
  nlinarith only [cap,reach,tr,rad i target,mul_nonneg Npos (mul_nonneg tpos positive.le)]

#print axioms first_removal_backup

end
end KMeansCompletion
