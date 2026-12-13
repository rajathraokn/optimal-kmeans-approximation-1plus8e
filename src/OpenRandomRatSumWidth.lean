import OpenRandomRatSubWidth
namespace KMeansTargetLaw
open scoped BigOperators Classical
noncomputable section

/-- Width of a signed finite rational sum used by both radius-search endpoints. -/
theorem random_rat_sum_width {X : Type*} (F : Finset X) (q : X → ℚ) (B : ℕ)
    (bounds : ∀ i ∈ F, (q i).num.natAbs ≤ 2^B ∧ (q i).den ≤ 2^B) :
    (∑ i ∈ F, q i).num.natAbs ≤ 2^(F.card*(B+1)) ∧ (∑ i ∈ F, q i).den ≤ 2^(F.card*(B+1)) :=
  by
    classical
    induction F using Finset.induction_on
    · simp
    rename_i i F hi ih
    have prev := ih (fun j hj => bounds j (Finset.mem_insert_of_mem hj))
    have qi := bounds i (Finset.mem_insert_self i F)
    let t := ∑ j ∈ F, q j
    have neg : (-t).num.natAbs ≤ 2^(F.card*(B+1)) ∧ (-t).den ≤ 2^(F.card*(B+1)) := by
      simpa [t, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den] using prev
    have step := random_rat_sub_width (q i) (-t) B (F.card*(B+1)) qi neg
    rw [sub_neg_eq_add] at step
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    suffices ex : F.card*(B+1)+(B+1) = B+F.card*(B+1)+1 by
      simpa only [ex] using step
    omega
#print axioms random_rat_sum_width
end
end KMeansTargetLaw
