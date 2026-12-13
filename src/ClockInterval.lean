import ClockBounds

/-! Exact rational endpoint intervals for the exponential moments used
in the compact kernel boxes. The Taylor polynomials integrate termwise. -/
namespace KMeansClock
open MeasureTheory Set Finset

def momentPoly (k : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ range 24, ((-x)^i / (i.factorial : ℚ)) / ((k+i : ℕ)+1 : ℚ)

def clockError : ℚ := 1 / 10^23

noncomputable section

def moment (k : ℕ) (x : ℝ) := ∫ t in (0:ℝ)..1, t^k * Real.exp (-(x*t))

private def integrand (k : ℕ) (x t : ℝ) :=
  ∑ i ∈ range 24, ((-x)^i / (i.factorial : ℝ))*t^(k+i)

private theorem integral_poly (k : ℕ) (x : ℚ) :
    (∫ t in (0:ℝ)..1, integrand k x t) = (momentPoly k x : ℝ) := by
  unfold integrand momentPoly
  rw [intervalIntegral.integral_finset_sum (fun i _ => (by fun_prop : Continuous
    (fun t : ℝ => ((-(x:ℝ))^i/(i.factorial:ℝ))*t^(k+i))).intervalIntegrable _ _)]
  push_cast
  apply sum_congr rfl
  intro i _
  simp [intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv]

private theorem uniform_error (k : ℕ) (x t : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1)
    (ht : 0 ≤ t) (hT : t ≤ 1) :
    |t^k * Real.exp (-(x*t)) - integrand k x t| ≤ (clockError : ℝ) := by
  have xt : |-(x*t)| ≤ 1 := by rw [abs_neg,abs_of_nonneg (mul_nonneg hx ht)]; nlinarith
  have h := Real.exp_bound xt (n := 24) (by decide)
  have he : |Real.exp (-(x*t)) - ∑ i ∈ range 24, (-(x*t))^i / (i.factorial : ℝ)| ≤
      (clockError : ℝ) := by
    refine h.trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) xt) (by positivity)).trans ?_)
    norm_num [clockError,Nat.factorial]
  have rep : integrand k x t = t^k * ∑ i ∈ range 24, (-(x*t))^i / (i.factorial : ℝ) := by
    unfold integrand
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_add,← neg_mul,mul_pow]
    ring
  rw [rep, ← mul_sub, abs_mul,abs_of_nonneg (pow_nonneg ht _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ht hT) (abs_nonneg _)).trans (by simpa using he)

theorem moment_error (k : ℕ) (x : ℚ) (hx : 0 ≤ x) (hX : x ≤ 1) :
    |moment k x - (momentPoly k x : ℝ)| ≤ (clockError : ℝ) := by
  let f := fun t : ℝ => t^k * Real.exp (-((x:ℝ)*t))
  let p := fun t : ℝ => integrand k x t
  have cf : Continuous f := by dsimp [f]; fun_prop
  have cp : Continuous p := by unfold p integrand; fun_prop
  have point (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := abs_le.mp (uniform_error k x t
    (by exact_mod_cast hx) (by exact_mod_cast hX) ht.1 ht.2)
  have minus := intervalIntegral.integral_sub (a := (0:ℝ)) (b := 1) (μ := volume)
    (f := f) (g := p) (cf.intervalIntegrable _ _) (cp.intervalIntegrable _ _)
  have ie := (cf.sub cp).intervalIntegrable (μ := volume) (0:ℝ) 1
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) ie
    (intervalIntegrable_const (c := (clockError:ℝ))) (fun t ht => (point t ht).2)
  have lo := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (intervalIntegrable_const (c := -(clockError:ℝ))) ie (fun t ht => (point t ht).1)
  change |(∫ t in (0:ℝ)..1, f t) - (momentPoly k x : ℝ)| ≤ _
  rw [← integral_poly k x]
  change |(∫ t in (0:ℝ)..1, f t) - (∫ t in (0:ℝ)..1, p t)| ≤ _
  rw [← minus,abs_le]
  exact ⟨by simpa using lo, by simpa using hi⟩

theorem moment_antitone (k : ℕ) : Antitone (moment k) := by
  intro x y h
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous (fun t : ℝ => t^k * Real.exp (-(y*t)))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => t^k * Real.exp (-(x*t)))).intervalIntegrable _ _)
  intro t ht
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right h ht.1))) (pow_nonneg ht.1 _)

/-- Exact computable endpoint bounds, valid throughout a rational interval. -/
theorem moment_interval (k : ℕ) (l h : ℚ) (x : ℝ) (hl : 0 ≤ l) (hH : h ≤ 1)
    (hlx : (l:ℝ) ≤ x) (hxh : x ≤ (h:ℝ)) :
    ((momentPoly k h-clockError : ℚ):ℝ) ≤ moment k x ∧
    moment k x ≤ ((momentPoly k l+clockError : ℚ):ℝ) := by
  have ord : l ≤ h := by exact_mod_cast hlx.trans hxh
  have hh := abs_le.mp (moment_error k h (hl.trans ord) hH)
  have ll := abs_le.mp (moment_error k l hl (ord.trans hH))
  push_cast
  exact ⟨(by linarith only [hh.1] : _ ≤ moment k h).trans (moment_antitone k hxh),
    (moment_antitone k hlx).trans (by linarith only [ll.2])⟩

theorem moment_clocks (x : ℝ) : value x = 1-moment 0 x ∧ slope x = moment 1 x := by
  constructor
  · simp [value,moment,intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-(x*t)))).intervalIntegrable _ _)]
  · simp [slope,moment]

#print axioms moment_interval
end
end KMeansClock
