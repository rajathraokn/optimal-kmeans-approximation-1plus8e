import PivotRelation

/-! Deterministic support reduction for a list of rational feature rows. -/
namespace KMeansPivot
open scoped BigOperators
variable {ι : Type*} [LinearOrder ι]

structure Reduction (S : Finset ι) (rows : List (ι → ℚ)) (w : ι → ℚ) where
  support : Finset ι
  weight : ι → ℚ
  subset : support ⊆ S
  nonnegative : ∀ i ∈ support, 0 ≤ weight i
  preserves : ∀ r ∈ rows, moment support r weight = moment S r w

omit [LinearOrder ι] in
theorem moment_step (S : Finset ι) (r w v : ι → ℚ) (t : ℚ) :
    moment S r (fun i => w i - t * v i) = moment S r w - t * moment S r v := by
  simp only [moment, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Move to the first boundary of the nonnegative orthant along the supplied
null direction. The finite minimum and all new weights use exact rationals. -/
def shrink (S : Finset ι) (rows : List (ι → ℚ)) (w : ι → ℚ)
    (hn : ∀ i ∈ S, 0 ≤ w i) (z : Direction S rows) :
    {out : Reduction S rows w // out.support.card < S.card} := by
  let v (i : ι) := if 0 < z.coeff z.witness then z.coeff i else -z.coeff i
  have pos : 0 < v z.witness := by
    dsimp only [v]
    split
    next h => exact h
    next h => exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) z.nonzero)
  have zero (r) (hr : r ∈ rows) : moment S r v = 0 := by
    by_cases h : 0 < z.coeff z.witness
    · simpa only [v, if_pos h] using z.vanishes r hr
    · simpa only [moment, v, if_neg h, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] using z.vanishes r hr
  let P := S.filter fun i => 0 < v i
  have pne : P.Nonempty := ⟨z.witness, Finset.mem_filter.mpr ⟨z.mem, pos⟩⟩
  let ratios := P.image fun i => w i / v i
  have ne : ratios.Nonempty := pne.image _
  let t := ratios.min' ne
  let u (i : ι) := w i - t * v i
  have boundary : 0 ≤ t ∧ ∃ j ∈ S, u j = 0 := by
    obtain ⟨j, hj, eq⟩ : ∃ j ∈ P, w j / v j = t := Finset.mem_image.mp (ratios.min'_mem ne)
    have hj' : j ∈ S ∧ 0 < v j := Finset.mem_filter.mp hj
    exact ⟨eq ▸ div_nonneg (hn j hj'.1) hj'.2.le, j, hj'.1, sub_eq_zero.mpr ((div_eq_iff hj'.2.ne').mp eq)⟩
  let T := S.filter fun i => u i ≠ 0
  have sub : T ⊆ S := Finset.filter_subset _ _
  have dec : T.card < S.card := by
    obtain ⟨j, hj, jz⟩ := boundary.2
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub, fun same => (Finset.mem_filter.mp (same ▸ hj : j ∈ T)).2 jz⟩)
  refine ⟨⟨T, u, sub, ?_, ?_⟩, dec⟩
  · intro i hi
    have hs := sub hi
    by_cases vi : 0 < v i
    · have le : t ≤ w i / v i := Finset.min'_le _ _ (Finset.mem_image_of_mem _
        (show i ∈ P from Finset.mem_filter.mpr ⟨hs,vi⟩))
      exact sub_nonneg.mpr ((le_div_iff₀ vi).mp le)
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos boundary.1 (le_of_not_gt vi)).trans (hn i hs))
  · intro r hr
    calc
      moment T r u = moment S r u := by
        apply Finset.sum_subset sub
        intro i hi ni
        have h : u i = 0 := by
          by_contra hnz
          exact ni (Finset.mem_filter.mpr ⟨hi, hnz⟩)
        simp [h]
      _ = moment S r w := by rw [show moment S r u = _ from moment_step S r w v t, zero r hr]; ring

/-- Stop after at most one pivot per input column. Include the constant row
among the features when total mass must be preserved. -/
def compress (S : Finset ι) (rows : List (ι → ℚ)) (w : ι → ℚ)
    (hn : ∀ i ∈ S, 0 ≤ w i) :
    {out : Reduction S rows w // out.support.card ≤ rows.length ∧ Independent out.support rows} :=
  match classify rows S with
  | .dependent z =>
    let step := shrink S rows w hn z
    let rest := compress step.val.support rows step.val.weight step.val.nonnegative
    ⟨⟨rest.val.support, rest.val.weight, rest.val.subset.trans step.val.subset,
      rest.val.nonnegative, fun r hr => (rest.val.preserves r hr).trans (step.val.preserves r hr)⟩, rest.property⟩
  | .independent size ind =>
    ⟨⟨S, w, Finset.Subset.rfl, hn, fun _ _ => rfl⟩, size, ind⟩
termination_by S.card
decreasing_by exact step.property

#print axioms shrink
#print axioms compress
end KMeansPivot
