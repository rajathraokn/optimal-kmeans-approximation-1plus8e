import OpenRandomRatMulWidth
import OpenRandomRatInvWidth
import OpenRandomRatSubWidth
import ClippedRadius
namespace KMeansTargetLaw
open scoped BigOperators Classical
noncomputable section

/-- Width of the actual interpolation expression, including a zero slope. -/
theorem random_interpolation_bits {X : Type*} (F : Finset X) (d : X → ℚ) (τ : ℚ) (k B : ℕ) (a b : ℚ)
    (hk : k ≤ 2^B)
    (h : ∀ q ∈ [a, b, incomingTotal F d τ a, incomingTotal F d τ b],
      q.num.natAbs ≤ 2^B ∧ q.den ≤ 2^B) :
    (trial F d τ k (a,b)).num.natAbs ≤ 2^(32*(B+1)) ∧ (trial F d τ k (a,b)).den ≤ 2^(32*(B+1)) :=
  by
    let L := incomingTotal F d τ a
    let R := incomingTotal F d τ b
    let bits (q : ℚ) (e : ℕ) := q.num.natAbs ≤ 2^e ∧ q.den ≤ 2^e
    have ha : bits a B := h _ (by simp)
    have hb : bits b B := h _ (by simp)
    have hl : bits L B := h _ (by simp [L])
    have hr : bits R B := h _ (by simp [R])
    have hk' : bits (k:ℚ) B := by
      simpa [bits, Nat.one_le_two_pow] using hk
    have num := random_rat_sub_width L (k:ℚ) B B hl hk'
    have den := random_rat_sub_width L R B B hl hr
    have inv := random_rat_inv_width _ _ den
    have ratio := random_rat_mul_width _ _ _ _ num inv
    have gap := random_rat_sub_width b a B B hb ha
    have term := random_rat_mul_width _ _ _ _ ratio gap
    have negbits (q : ℚ) (e : ℕ) (bound : bits q e) : bits (-q) e := by
      simpa [bits, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den] using bound
    have bound := random_rat_sub_width _ _ _ _ ha (negbits _ _ term)
    rw [sub_neg_eq_add] at bound
    change bits (a + ((L - k)*(L-R)⁻¹)*(b-a)) (32*(B+1))
    have widen : 2^(B+((B+B+1+(B+B+1))+(B+B+1))+1) ≤ 2^(32*(B+1)) := by
      apply Nat.pow_le_pow_right (by decide)
      omega
    rcases bound with ⟨hn, hd⟩
    exact ⟨le_trans hn widen, le_trans hd widen⟩
#print axioms random_interpolation_bits
end
end KMeansTargetLaw
