import ClippedRadius
namespace KMeansTargetLaw
noncomputable section

/-- Width of a reduced rational product from the widths of its two operands. -/
theorem random_rat_mul_width (x y : ℚ) (a b : ℕ)
    (hx : x.num.natAbs ≤ 2^a ∧ x.den ≤ 2^a)
    (hy : y.num.natAbs ≤ 2^b ∧ y.den ≤ 2^b) :
    (x*y).num.natAbs ≤ 2^(a+b) ∧ (x*y).den ≤ 2^(a+b) :=
  by
    have hn : (x*y).num.natAbs ≤ x.num.natAbs*y.num.natAbs := by
      rw [Rat.mul_num, ← Int.natAbs_mul]
      exact Int.natAbs_ediv_le_natAbs _ _
    have hd := Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.mul_den_dvd x y)
    rw [pow_add]
    have capN := Nat.mul_le_mul hx.1 hy.1
    have capD := Nat.mul_le_mul hx.2 hy.2
    exact ⟨le_trans hn capN, le_trans hd capD⟩
#print axioms random_rat_mul_width
end
end KMeansTargetLaw
