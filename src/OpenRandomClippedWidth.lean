import ClippedRadius
namespace KMeansTargetLaw
noncomputable section

/-- Bit width of one clipped incoming-edge probability in the physical graph sampler. -/
theorem random_clipped_width (τ d v : ℚ) (tpos : 0 < τ) (x y z : ℕ)
    (hd : d.den ≤ 2^x) (hv : v.den ≤ 2^y) (ht : τ.num.natAbs ≤ 2^z) :
    (clip τ d v).den ≤ 2^(x+y+z) :=
  by
    have prodDen (u w : ℚ) : (u*w).den ≤ u.den*w.den :=
      Nat.le_of_dvd (Nat.mul_pos u.den_pos w.den_pos) (Rat.mul_den_dvd u w)
    have plus := Nat.le_of_dvd (Nat.mul_pos (1:ℚ).den_pos (-(d*v)).den_pos)
      (Rat.add_den_dvd 1 (-(d*v)))
    have diff : (1-d*v).den ≤ (d*v).den := by
      simpa [sub_eq_add_neg, Rat.den_neg_eq_den] using plus
    have nz : τ.num ≠ 0 := Rat.num_ne_zero.mpr tpos.ne'
    have inv : (τ⁻¹).den ≤ τ.num.natAbs := by
      rw [Rat.inv_def, Rat.den_divInt, if_neg nz]
      exact Nat.div_le_self _ _
    have mid : ((1-d*v)/τ).den ≤ 2^(x+y+z) := by
      rw [div_eq_mul_inv, pow_add, pow_add]
      exact (prodDen _ _).trans (Nat.mul_le_mul (diff.trans ((prodDen d v).trans (Nat.mul_le_mul hd hv))) (inv.trans ht))
    have one : 1 ≤ 2^(x+y+z) := Nat.one_le_two_pow
    unfold clip
    simp only [min_def, max_def]
    split_ifs <;> try exact mid
    exact one
    exact one
    exact one
#print axioms random_clipped_width
end
end KMeansTargetLaw
