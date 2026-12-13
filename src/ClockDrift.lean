import ClockBounds
import KMeansAccumulation

/-! The identities in (1), (18), and time-zero normalization for the
integral clock used by the kernel certificate. -/
namespace KMeansClock
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

private theorem exp_neg_mul_deriv (x t : ℝ) :
    HasDerivAt (fun v => Real.exp (-(x*v))) (Real.exp (-(x*t))*(-x)) t := by
  simpa using (((hasDerivAt_id t).const_mul x).neg.exp)

theorem closed_forms (x : ℝ) (hx : x ≠ 0) :
    value x = 1-(1-Real.exp (-x))/x ∧
    slope x = (1-(1+x)*Real.exp (-x))/x^2 := by
  have iv (t : ℝ) : HasDerivAt (fun v => v+Real.exp (-(x*v))/x)
      (1-Real.exp (-(x*t))) t := by
    refine HasDerivAt.congr_deriv ((hasDerivAt_id t).add ((exp_neg_mul_deriv x t).div_const x)) ?_
    field_simp; ring
  have ij (t : ℝ) : HasDerivAt (fun v => -(v/x+1/x^2)*Real.exp (-(x*v)))
      (t*Real.exp (-(x*t))) t := by
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id t).div_const x).add_const (1/x^2)).neg.mul
      (exp_neg_mul_deriv x t))) ?_
    simp only [Pi.neg_apply, Pi.add_apply, id]; field_simp; ring
  have eI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => iv t) ((by fun_prop : Continuous
      (fun t => 1-Real.exp (-(x*t)))).intervalIntegrable _ _)
  have eJ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => ij t) ((by fun_prop : Continuous
      (fun t => t*Real.exp (-(x*t)))).intervalIntegrable _ _)
  constructor
  · rw [value,eI]; simp; ring
  · rw [slope,eJ]; simp; field_simp; ring

theorem clock_initial : 1+8*value 1 = KMeansAccumulation.initialCoefficient := by
  rw [(closed_forms 1 one_ne_zero).1]; rfl

theorem value_hasDerivAt (x : ℝ) (hx : 0 < x) : HasDerivAt value (slope x) x := by
  have he := ((hasDerivAt_id x).neg.exp)
  have h := (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_const x (1:ℝ)).sub he).div
    (hasDerivAt_id x) hx.ne')
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t => 1-(1-Real.exp (-t))/t)
  · refine HasDerivAt.congr_deriv (h) ?_
    rw [(closed_forms x hx.ne').2]; simp; field_simp; ring
  · filter_upwards [lt_mem_nhds hx] with t ht using (closed_forms t ht.ne').1

private def second (x : ℝ) := ((x^2+2*x+2)*Real.exp (-x)-2)/x^3

private theorem slope_hasDerivAt (x : ℝ) (hx : 0 < x) : HasDerivAt slope (second x) x := by
  have num := (hasDerivAt_const x (1:ℝ)).sub
    (((hasDerivAt_id x).const_add 1).mul (hasDerivAt_id x).neg.exp)
  have h := num.div (hasDerivAt_pow 2 x) (pow_ne_zero _ hx.ne')
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t => (1-(1+t)*Real.exp (-t))/t^2)
  · refine HasDerivAt.congr_deriv (h) ?_
    simp [second]; field_simp; ring
  · filter_upwards [lt_mem_nhds hx] with t ht using (closed_forms t ht.ne').2

def A (x : ℝ) := 1+8*value x
def B (x : ℝ) := 8*slope x

/-- Both identities used in the coefficient of V in (24a), for every
positive physical clock. The derivative here is the mathlib derivative. -/
theorem identities (x : ℝ) (hx : 0 < x) :
    (1+x)*A x+x*B x-1=9*x ∧ A x+(2+x)*B x+x*deriv B x=9 := by
  have hb : HasDerivAt B (8*second x) x := (slope_hasDerivAt x hx).const_mul 8
  rw [hb.deriv]
  obtain ⟨hi,hj⟩ := closed_forms x hx.ne'
  unfold A B
  rw [hi,hj]
  constructor
  · field_simp [hx.ne']; ring
  · unfold second; field_simp [hx.ne']; ring

/-- Equation (18) for the frozen client state along the exponential clock. -/
theorem physical_clock_deriv (ξ y V b : ℝ) :
    let x := Real.exp (-ξ)
    HasDerivAt (fun t => (A (Real.exp (-t))+B (Real.exp (-t))*(y-Real.exp (-t)))*V+(1-y)*b)
      (-x*(y-x)*deriv B x*V) ξ := by
  let x := Real.exp (-ξ)
  have hx : 0 < x := Real.exp_pos _
  have hx' : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-x) ξ := by
    simpa [x] using (hasDerivAt_id ξ).neg.exp
  have ha : HasDerivAt A (B x) x := ((value_hasDerivAt x hx).const_mul 8).const_add 1
  have hb : HasDerivAt B (8*second x) x := (slope_hasDerivAt x hx).const_mul 8
  have h := (((ha.comp ξ hx').add ((hb.comp ξ hx').mul ((hasDerivAt_const ξ y).sub hx'))).mul_const V).add_const ((1-y)*b)
  change HasDerivAt _ (-x*(y-x)*deriv B x*V) ξ
  rw [hb.deriv]
  refine HasDerivAt.congr_deriv (h) ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, x]; ring

#print axioms clock_initial
#print axioms identities
#print axioms physical_clock_deriv
end
end KMeansClock
