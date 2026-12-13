import ClippedRadius
namespace KMeansTargetLaw
open scoped BigOperators Classical
noncomputable section

/-- Reduced denominator of the sum of clipped edge marginals. -/
theorem random_clip_total_den {X : Type*} (F : Finset X) (d : X → ℚ) (τ v : ℚ) (b : ℕ)
    (h : ∀ i ∈ F, (clip τ (d i) v).den ≤ 2^b) :
    (incomingTotal F d τ v).den ≤ 2^(F.card*b) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [incomingTotal]
  | @insert i F hi ih =>
    have hF := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hi' := h i (Finset.mem_insert_self i F)
    have hx := Nat.le_of_dvd (Nat.mul_pos (clip τ (d i) v).den_pos (incomingTotal F d τ v).den_pos)
      (Rat.add_den_dvd (clip τ (d i) v) (incomingTotal F d τ v))
    have cap := hx.trans (Nat.mul_le_mul hi' hF)
    rw [show incomingTotal (insert i F) d τ v = clip τ (d i) v + incomingTotal F d τ v by simp [incomingTotal, hi]]
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, pow_add]
    simpa only [Nat.mul_comm] using cap

#print axioms random_clip_total_den
end
end KMeansTargetLaw
