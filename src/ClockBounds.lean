import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Integral forms of I and I' from (1), with exact polynomial envelopes. -/
namespace KMeansClock
open MeasureTheory Set
noncomputable section

def value (x : ℝ) := ∫ t in (0:ℝ)..1, 1 - Real.exp (-(x*t))
def slope (x : ℝ) := ∫ t in (0:ℝ)..1, t * Real.exp (-(x*t))

def valueHi (x : ℝ) := x/2-x^2/6+x^3/24-x^4/120+x^5/720
def slopeHi (x : ℝ) := 1/2-x/3+x^2/8-x^3/30+x^4/144-x^5/840+x^6/5760

private def p5 (v : ℝ) := 1-v+v^2/2-v^3/6+v^4/24-v^5/120
private def p6 (v : ℝ) := p5 v+v^6/720

private theorem exp_enclosure (v : ℝ) (hv : 0 ≤ v) :
    p5 v ≤ Real.exp (-v) ∧ Real.exp (-v) ≤ p6 v := by
  have deriv5 (x : ℝ) : HasDerivAt (fun t => Real.exp t*p5 t) (-(Real.exp x*x^5/120)) x := by
    unfold p5
    convert (Real.hasDerivAt_exp x).mul ((((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 5 x).div_const 120)) using 1
    · funext t; simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, id]; try ring
    · simp; ring
  have deriv6 (x : ℝ) : HasDerivAt (fun t => Real.exp t*p6 t) (Real.exp x*x^6/720) x := by
    have e := (deriv5 x).add ((Real.hasDerivAt_exp x).mul ((hasDerivAt_pow 6 x).div_const 720))
    convert e using 1
    · funext t; simp [p6]; ring
    · simp; ring
  have h5 := antitoneOn_of_hasDerivWithinAt_nonpos (D := Ici (0:ℝ)) (convex_Ici 0)
    (f := fun t => Real.exp t*p5 t) (f' := fun t => -(Real.exp t*t^5/120))
    (by unfold p5; fun_prop) (fun x _ => (deriv5 x).hasDerivWithinAt)
    (fun x hx => by have h : 0 ≤ x := interior_subset hx; exact neg_nonpos.mpr (by positivity))
  have h6 := monotone_of_hasDerivAt_nonneg deriv6 (fun x => by positivity)
  have lo := h5 (show (0:ℝ) ∈ Ici 0 by simp) (show v ∈ Ici 0 from hv) hv
  have hi := h6 hv
  change Real.exp v * p5 v ≤ Real.exp 0 * p5 0 at lo
  change Real.exp 0 * p6 0 ≤ Real.exp v * p6 v at hi
  rw [Real.exp_zero, one_mul, show p5 0 = 1 by norm_num [p5]] at lo
  rw [Real.exp_zero, one_mul, show p6 0 = 1 by norm_num [p5,p6]] at hi
  rw [Real.exp_neg, ← one_div]
  exact ⟨(le_div_iff₀ (Real.exp_pos v)).mpr (by linarith only [lo]),
    (div_le_iff₀ (Real.exp_pos v)).mpr (by linarith only [hi])⟩

private theorem polynomialIntegrals (x : ℝ) :
    (∫ t in (0:ℝ)..1, 1-p5 (x*t)) = valueHi x ∧
    (∫ t in (0:ℝ)..1, t*p6 (x*t)) = slopeHi x := by
  let mono := fun (k : ℕ) (c : ℝ) (t : ℝ) => c*t^k
  have term (k : ℕ) (c : ℝ) : (∫ t in (0:ℝ)..1, mono k c t) = c/(k+1) := by
    simp [mono, intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv]
  have hv (t : ℝ) : 1-p5 (x*t) = mono 1 x t - mono 2 (x^2/2) t +
      mono 3 (x^3/6) t - mono 4 (x^4/24) t + mono 5 (x^5/120) t := by dsimp [mono,p5]; ring
  have hs (t : ℝ) : t*p6 (x*t) = mono 1 1 t - mono 2 x t +
      mono 3 (x^2/2) t - mono 4 (x^3/6) t + mono 5 (x^4/24) t -
      mono 6 (x^5/120) t + mono 7 (x^6/720) t := by dsimp [mono,p5,p6]; ring
  constructor
  · simp_rw [hv]
    simp (disch := (apply Continuous.intervalIntegrable; dsimp [mono]; fun_prop)) only
      [intervalIntegral.integral_add, intervalIntegral.integral_sub, term, valueHi]; push_cast; ring
  · simp_rw [hs]
    simp (disch := (apply Continuous.intervalIntegrable; dsimp [mono]; fun_prop)) only
      [intervalIntegral.integral_add, intervalIntegral.integral_sub, term, slopeHi]; push_cast; ring

/-- Uniform real bounds at the manuscript's clock, including x = 0. -/
theorem envelopes (x : ℝ) (hx : 0 ≤ x) :
    value x ≤ valueHi x ∧ slope x ≤ slopeHi x ∧ 0 ≤ slope x ∧ slope x ≤ 1/2 := by
  obtain ⟨eI,eJ⟩ := polynomialIntegrals x
  have ie (f : ℝ → ℝ) (h : Continuous f) := h.intervalIntegrable (μ := volume) (0:ℝ) 1
  have I := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1)
    (by norm_num) (ie _ (by fun_prop : Continuous (fun t : ℝ => 1-Real.exp (-(x*t)))))
    (ie _ (by unfold p5; fun_prop : Continuous (fun t : ℝ => 1-p5 (x*t))))
    (fun t ht => sub_le_sub_left (exp_enclosure (x*t) (mul_nonneg hx ht.1)).1 1)
  have J := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1)
    (by norm_num) (ie _ (by fun_prop : Continuous (fun t : ℝ => t*Real.exp (-(x*t)))))
    (ie _ (by unfold p6 p5; fun_prop : Continuous (fun t : ℝ => t*p6 (x*t))))
    (fun t ht => mul_le_mul_of_nonneg_left (exp_enclosure (x*t) (mul_nonneg hx ht.1)).2 ht.1)
  have up : slope x ≤ ∫ t in (0:ℝ)..1, t := by
    apply intervalIntegral.integral_mono_on (by norm_num) (ie _ (by fun_prop)) (ie _ continuous_id)
    intro t ht
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx ht.1))) ht.1
  refine ⟨I.trans_eq eI, J.trans_eq eJ, ?_, ?_⟩
  · apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht; exact mul_nonneg ht.1 (Real.exp_pos _).le
  · simpa [integral_id] using up

#print axioms envelopes
end
end KMeansClock
