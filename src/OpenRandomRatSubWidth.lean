import ClippedRadius
namespace KMeansTargetLaw
noncomputable section

/-- Width of a reduced rational difference from the widths of its two operands. -/
theorem random_rat_sub_width (x y : ℚ) (a b : ℕ)
    (hx : x.num.natAbs ≤ 2^a ∧ x.den ≤ 2^a)
    (hy : y.num.natAbs ≤ 2^b ∧ y.den ≤ 2^b) :
    (x-y).num.natAbs ≤ 2^(a+b+1) ∧ (x-y).den ≤ 2^(a+b+1) :=
  by
    have numRaw : (x-y).num.natAbs ≤ (x.num*(y.den:ℤ)-y.num*(x.den:ℤ)).natAbs := by
      rw [Rat.sub_def, Rat.normalize_eq]
      exact Int.natAbs_ediv_le_natAbs _ _
    have denRaw : (x-y).den ≤ x.den*y.den := by
      rw [Rat.sub_def, Rat.normalize_eq]
      exact Nat.div_le_self _ _
    have tri := Int.natAbs_sub_le (x.num*(y.den:ℤ)) (y.num*(x.den:ℤ))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at tri
    have first := Nat.mul_le_mul hx.1 hy.2
    have second : y.num.natAbs*x.den ≤ 2^a*2^b := by
      simpa only [Nat.mul_comm] using Nat.mul_le_mul hy.1 hx.2
    have hn := numRaw.trans (tri.trans (Nat.add_le_add first second))
    have hd := denRaw.trans (Nat.mul_le_mul hx.2 hy.2)
    rw [pow_succ, pow_add]
    rw [Nat.mul_two]
    refine ⟨hn, hd.trans ?_⟩
    exact Nat.le_add_right _ _
#print axioms random_rat_sub_width
end
end KMeansTargetLaw
