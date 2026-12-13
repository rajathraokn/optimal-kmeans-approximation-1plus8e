import Mathlib.Tactic

namespace KMeansGrid
/-- GP.4, the endpoint selection in a linked block after the chord
replacement of the diagonal terms. -/
theorem linked_endpoint (A B C l r : ℝ) (hA : A ≤ 0) (hl : l < 0) (hr : 0 < r) :
    min (A*l^2+B*l+C) (A*r^2+B*r+C) ≤ C := by
  rcases le_total (A*l^2+B*l+C) C with h | h
  · exact min_le_of_left_le h
  · apply min_le_of_right_le
    have slope : A*l+B ≤ 0 := by
      by_contra! hpos
      linarith only [mul_neg_of_neg_of_pos hl hpos, h]
    have right := mul_le_mul_of_nonpos_left (show l ≤ r by linarith) hA
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show A*r+B ≤ 0 by linarith) hr.le]

#print axioms linked_endpoint
end KMeansGrid
