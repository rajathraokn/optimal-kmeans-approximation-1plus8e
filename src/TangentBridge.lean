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

/-- This is the complete four-endpoint gap used by the executable, including
the ordering and both signs of the multiplier terms. -/
noncomputable def gap (e e' b b' : Bool) (x v U Z t t' : ℝ) : ℝ :=
  let W := 1-U-Z
  let w := (1-x)*v
  let y := x+w
  let τ := (21/25)*KMeansClock.slope x
  let P := 4*KMeansClock.slope x
  let a := 1+8*KMeansClock.value x+2*P*w
  endpoint e b U Z W t τ a P y + endpoint e' b' Z U W t' τ a P y -
    (2*(9+2*P*w^2)*W^2 +
      KMeansFrozen.multiplier e (min 11 (max 0 (U/W)))*(Z^2-W^2) +
      KMeansFrozen.multiplier e' (min 11 (max 0 (Z/W)))*(U^2-W^2))

/-- The nonpositive gap computed by the replay implies exactly the remaining
project obligation whenever the two model-independent tangent points exist. -/
theorem remaining_of_gaps (cover :
    ∀ (e e' : Bool) (x v U Z : ℝ),
      0 ≤ x → x ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ U → 0 ≤ Z → U+Z<1 → ordered e e' U Z →
      ¬ localTube e e' (U/(1-U-Z)) (Z/(1-U-Z)) ((1-x)*v) →
      ∃ t t' : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧
        ∀ b b' : Bool, gap e e' b b' x v U Z t t' ≤ 0) : remaining := by
  intro e e' x v U Z hx hX hv hV hU hZ hW ho W w y τ P a htube _ _
  obtain ⟨t,t',ht,hT,ht',hT',bounds⟩ := cover e e' x v U Z hx hX hv hV hU hZ hW ho htube
  refine ⟨t,t',ht,hT,ht',hT',?_⟩
  have posW : 0 < 1-U-Z := by linarith
  obtain ⟨_,_,js,jl⟩ := KMeansClock.envelopes x hx
  have denom (r : ℚ) (hr : r ≤ 1) : 1-τ*(r:ℝ) ≠ 0 := by
    have rb : (r:ℝ) ≤ 1 := by exact_mod_cast hr
    have tz : 0 ≤ τ := by dsimp [τ]; positivity
    have tb : τ ≤ 1/2 := by dsimp [τ]; linarith
    have := mul_le_mul_of_nonneg_left rb tz
    linarith
  intro b b'
  have bound := bounds b b'
  dsimp only [gap] at bound
  rw [clamped_multiplier e _ (div_nonneg hU posW.le),
    clamped_multiplier e' _ (div_nonneg hZ posW.le),
    endpoint_eq_tangent _ _ _ _ _ _ _ _ _ _ (denom t hT),
    endpoint_eq_tangent _ _ _ _ _ _ _ _ _ _ (denom t' hT')] at bound
  exact sub_nonpos.mp bound

#print axioms clamped_multiplier
#print axioms remaining_of_gaps
#print axioms endpoint_eq_tangent
end KMeansIntegerReplay
