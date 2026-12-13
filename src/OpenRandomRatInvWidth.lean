import ClippedRadius
namespace KMeansTargetLaw
noncomputable section

/-- Inversion preserves a joint bit bound on a rational numerator and denominator. -/
theorem random_rat_inv_width (x : ℚ) (a : ℕ)
    (hx : x.num.natAbs ≤ 2^a ∧ x.den ≤ 2^a) :
    (x⁻¹).num.natAbs ≤ 2^(a) ∧ (x⁻¹).den ≤ 2^(a) :=
  by
    by_cases zero : x = 0
    · subst x
      simpa only [inv_zero] using hx
    have nz : x.num ≠ 0 := Rat.num_ne_zero.mpr zero
    obtain ⟨c, hn, hd⟩ := Rat.num_den_mk nz (Rat.inv_def x)
    have hc : c ≠ 0 := by
      intro z
      apply nz
      simpa [z] using hd
    have pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
    have n := congrArg Int.natAbs hn
    have d := congrArg Int.natAbs hd
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at n d
    have nle : (x⁻¹).num.natAbs ≤ x.den := n ▸ Nat.le_mul_of_pos_left _ pos
    have dle : (x⁻¹).den ≤ x.num.natAbs := d ▸ Nat.le_mul_of_pos_left _ pos
    apply And.intro (nle.trans hx.2)
    apply dle.trans
    exact d ▸ hx.1
#print axioms random_rat_inv_width
end
end KMeansTargetLaw
