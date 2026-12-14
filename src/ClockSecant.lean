import Centered

namespace KMeansCentered
open MeasureTheory KMeansClock KMeansBox
open scoped BigOperators

/-- The tangent-line inequality for exp, with a different prefactor at each
endpoint, bounds the integral's secant without differentiating an integral. -/
private theorem moment_tangent (k : ℕ) (u v : ℝ) :
    -(u-v)*moment (k+1) v ≤ moment k u-moment k v := by
  let f := fun x t : ℝ => t^k * Real.exp (-(x*t))
  let g := fun t : ℝ => -(u-v)*(t^(k+1)*Real.exp (-(v*t)))
  have cf (x : ℝ) : Continuous (f x) := by dsimp [f]; fun_prop
  have cg : Continuous g := by dsimp [g]; fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1)
    (by norm_num) (cg.intervalIntegrable _ _)
    (((cf u).sub (cf v)).intervalIntegrable _ _) (fun t ht => by
      have expBound := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(u-v)*t))
        (Real.exp_pos (-(v*t))).le
      rw [← Real.exp_add,show -(u-v)*t+ -(v*t) = -(u*t) by ring] at expBound
      have bound := mul_le_mul_of_nonneg_left expBound (pow_nonneg ht.1 k)
      dsimp [f,g]
      rw [pow_succ]
      nlinarith only [bound])
  dsimp [g] at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((cf u).intervalIntegrable _ _) ((cf v).intervalIntegrable _ _)] at h
  exact h

def momentSlope (k : ℕ) (B : Box) : Box := 0-Box.momentBox (k+1) B

def momentJet (k : ℕ) (A : Jet) : Jet :=
  ⟨Box.momentBox k A.val,fun i => momentSlope k A.val*A.d i⟩

end KMeansCentered
