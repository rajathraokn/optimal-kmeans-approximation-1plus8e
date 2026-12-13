import ClockDrift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Uniform first-order control for the physical exponential clock.
A compact-horizon modulus suffices because the horizon is fixed before
the rational step size is chosen. -/
namespace KMeansPhysicalCopies
open KMeansClock MeasureTheory Set
open scoped Topology
noncomputable section

def xclock (t : ℝ) := Real.exp (-t)
def clockM (t : ℝ) := 8*value (xclock t) - xclock t*B (xclock t)
def clockCoef (t y : ℝ) := A (xclock t)+B (xclock t)*(y-xclock t)
def clockSlope (t y : ℝ) := -(y-xclock t)*(9-A (xclock t)-(2+xclock t)*B (xclock t))

theorem clock_formula (t y : ℝ) :
    clockCoef t y = 1+clockM t+B (xclock t)*y := by
  dsimp [clockCoef,clockM,A]; ring

theorem clock_slope_eq (t y : ℝ) :
    clockSlope t y = -(xclock t)*(y-xclock t)*deriv B (xclock t) := by
  have id := (identities (xclock t) (Real.exp_pos _)).2
  unfold clockSlope
  linear_combination (y-xclock t)*id

theorem coef_deriv (t y : ℝ) : HasDerivAt (fun z => clockCoef z y) (clockSlope t y) t := by
  rw [clock_slope_eq]
  simpa only [clockCoef,xclock,mul_one,mul_zero,add_zero] using physical_clock_deriv t y 1 0

theorem slope_continuous : Continuous (fun z : ℝ × ℝ => clockSlope z.1 z.2) := by
  have ea (t : ℝ) : A (xclock t) = 1+8*(1-(1-Real.exp (-(xclock t)))/(xclock t)) := by
    exact congrArg (fun r : ℝ => 1+8*r) (closed_forms _ (Real.exp_ne_zero _)).1
  have eb (t : ℝ) : B (xclock t) =
       8*((1-(1+xclock t)*Real.exp (-(xclock t)))/(xclock t)^2) := by
    exact congrArg (fun r : ℝ => 8*r) (closed_forms _ (Real.exp_ne_zero _)).2
  simp only [clockSlope,ea,eb]
  unfold xclock
  fun_prop (disch := intro z; positivity)

theorem clock_ranges (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ clockM t ∧ clockM t ≤ 8 ∧ 4*Real.exp (-1) ≤ B (xclock t) ∧ B (xclock t) ≤ 4 := by
  let x := xclock t
  have x0 : 0 ≤ x := (Real.exp_pos _).le
  have x1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have I (f : ℝ → ℝ) (hc : Continuous f) := hc.intervalIntegrable (μ:=volume) (0:ℝ) 1
  have cross : x*slope x ≤ value x := by
    rw [KMeansClock.slope,KMeansClock.value,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num) (I _ (by fun_prop)) (I _ (by fun_prop))
    intro u _
    have bound := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x*u)) (Real.exp_pos (-(x*u))).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at bound
    linarith only [bound]
  have upper : value x ≤ 1 := by
    have order := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun u : ℝ => 1-Real.exp (-(x*u))) (g:=fun _ => (1:ℝ))
      (show (0:ℝ)≤1 by norm_num) (I _ (by fun_prop)) (I _ continuous_const) (fun u _ => sub_le_self _ (Real.exp_pos _).le)
    simpa [value] using order
  have lower : (∫ u in (0:ℝ)..1, u*Real.exp (-1)) ≤ slope x := by
    apply intervalIntegral.integral_mono_on (by norm_num) (I _ (by fun_prop)) (I _ (by fun_prop))
    intro u hu
    apply mul_le_mul_of_nonneg_left _ hu.1
    apply Real.exp_le_exp.mpr
    have xu := mul_le_mul x1 hu.2 hu.1 (by norm_num)
    linarith
  rw [intervalIntegral.integral_mul_const,integral_id] at lower
  norm_num at lower
  have sl := envelopes x x0
  change 0 ≤ 8*value x-x*(8*slope x) ∧ 8*value x-x*(8*slope x) ≤ 8 ∧
    4*Real.exp (-1) ≤ 8*slope x ∧ 8*slope x ≤ 4
  exact ⟨by linarith only [cross],by linarith only [upper,mul_nonneg x0 sl.2.2.1],by linarith only [lower],
    by linarith only [sl.2.2.2]⟩

/-- A single modulus works simultaneously for every mass y on a
prescribed finite horizon. No graph, sample, client, or cost enters it. -/
theorem clock_taylor (horizon η : ℝ) (hη : 0 < η) :
    ∃ stepMax > 0, ∀ t y ℓ : ℝ, 0 ≤ t → t+ℓ ≤ horizon → 0 ≤ y → y ≤ 1 →
      0 < ℓ → ℓ < stepMax →
      |clockCoef (t+ℓ) y-clockCoef t y-ℓ*clockSlope t y| ≤ η*ℓ := by
  let D := Icc (0:ℝ) horizon ×ˢ Icc (0:ℝ) 1
  have compact : IsCompact D := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,close⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous slope_continuous.continuousOn) η hη
  refine ⟨δ,hδ,?_⟩
  intro t y ℓ ht upper y0 y1 hℓ tick
  have inc : t<t+ℓ := by linarith
  obtain ⟨c,hc,hval⟩ := exists_hasDerivAt_eq_slope (fun z => clockCoef z y) (fun z => clockSlope z y) inc
    (fun z _ => (coef_deriv z y).continuousAt.continuousWithinAt) (fun z _ => coef_deriv z y)
  have ca : (c,y) ∈ D := ⟨⟨ht.trans hc.1.le,hc.2.le.trans upper⟩,⟨y0,y1⟩⟩
  have ta : (t,y) ∈ D := ⟨⟨ht,inc.le.trans upper⟩,⟨y0,y1⟩⟩
  have near : dist (c,y) (t,y)<δ := by
    simp [Prod.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hc.1.le),hδ]
    linarith only [tick,hc.2]
  have dev := (close (c,y) ca (t,y) ta near).le
  change |clockSlope c y-clockSlope t y|≤η at dev
  rw [show t+ℓ-t = ℓ by ring] at hval
  have diff := (eq_div_iff hℓ.ne').mp hval
  rw [← diff]
  rw [show clockSlope c y*ℓ-ℓ*clockSlope t y=(clockSlope c y-clockSlope t y)*ℓ by ring,
    abs_mul,abs_of_pos hℓ]
  exact mul_le_mul_of_nonneg_right dev hℓ.le


theorem slope_bound (t y : ℝ) (ht : 0 ≤ t) (hy : 0 ≤ y ∧ y ≤ 1) : |clockSlope t y| ≤ 16 := by
  let x := xclock t
  have x0 : 0 ≤ x := (Real.exp_pos _).le
  have x1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  obtain ⟨m0,m8,_,bu⟩ := clock_ranges t ht
  have b0 : 0≤B x := mul_nonneg (by norm_num) (envelopes x x0).2.2.1
  have Aeq : A x=1+clockM t+x*B x := by dsimp [A,clockM,x]; ring
  have Ahi : A x≤13 := by linarith only [Aeq,m8,bu,mul_le_mul x1 bu b0 (by norm_num)]
  have Alo : 1≤A x := by linarith only [Aeq,m0,mul_nonneg x0 b0]
  have prod := mul_le_mul (show 2+x≤3 by linarith) bu b0 (by norm_num)
  have p0 := mul_nonneg (show 0≤2+x by linarith) b0
  have abs1 : |-(y-x)| ≤ 1 := abs_le.mpr ⟨by linarith only [hy.2,x0],by linarith only [hy.1,x1]⟩
  have abs2 : |9-A x-(2+x)*B x| ≤ 16 := abs_le.mpr ⟨by linarith only [prod,Ahi],by linarith only [Alo,p0]⟩
  unfold clockSlope
  rw [abs_mul]
  exact (mul_le_mul abs1 abs2 (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

def tickLimit (H η : ℝ) (hη : 0 < η) := (clock_taylor H η hη).choose

theorem tickLimit_pos (H η : ℝ) (hη : 0 < η) : 0 < tickLimit H η hη :=
  (clock_taylor H η hη).choose_spec.1

#print axioms clock_ranges
#print axioms clock_taylor
end
end KMeansPhysicalCopies
