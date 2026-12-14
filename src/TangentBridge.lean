import KernelDomain

/-! The integer replay evaluates the two tangent endpoints in this factored
form. The equality below identifies them with the tangent used in the
finite-client comparison theorem. -/
namespace KMeansIntegerReplay
open KMeansKernel

noncomputable def endpoint (e b : Bool) (U Z W t τ a P y : ℝ) : ℝ :=
  let α := factor e τ
  let k := α * (U+Z)
  let v := (1-τ*t)⁻¹
  let base := U+k*v
  let offset := (1-t)*(2*base*k*τ*v^2)
  let core := if b then a*U^2+2*P*y*W^2+(1-t)*offset
              else base^2-max 0 (Z^2-a*U^2)-t*offset
  core + if e then (if b then 1-y else 1)*P*(W^2+U^2) else 0

theorem endpoint_eq_tangent (e b : Bool) (U Z W t τ a P y : ℝ)
    (h : 1-τ*t ≠ 0) :
    endpoint e b U Z W t τ a P y = tangent e b U Z W t τ a P y := by
  cases e <;> cases b <;>
    simp only [endpoint, tangent, homRow, gradient, bit, factor, Bool.false_eq_true,
      ite_false, ite_true, zero_mul, zero_add, sub_zero, add_zero, one_mul] <;>
    field_simp [h, show 1-t*τ ≠ 0 by rw [mul_comm]; exact h] <;> ring

/-- Capping a physical nonnegative ratio at 11 in the lookup preserves both
multiplier values, including the case of arbitrarily small positive W. -/
theorem clamped_multiplier (e : Bool) (r : ℝ) (hr : 0 ≤ r) :
    KMeansFrozen.multiplier e (min 11 (max 0 r)) = KMeansFrozen.multiplier e r := by
  rw [max_eq_right hr]
  by_cases h : r ≤ 11
  · rw [min_eq_right h]
  · rw [min_eq_left (le_of_not_ge h), KMeansFrozen.on_tail e 11 (by norm_num),
      KMeansFrozen.on_tail e r (by linarith)]

end KMeansIntegerReplay
