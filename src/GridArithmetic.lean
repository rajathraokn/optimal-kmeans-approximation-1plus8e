import Mathlib.Tactic

namespace KMeansGrid
/-- The penalty parameter can be found by testing v²/4 < ν² < v²,
with ν either an integer power of two or three quarters of one. -/
theorem dyadic_between (v : ℝ) (hv : 0 < v) :
    ∃ (m : ℤ) (ν : ℚ), (ν = (2:ℚ)^m ∨ ν = 3/4*(2:ℚ)^m) ∧ v/2 < (ν:ℝ) ∧ (ν:ℝ) < v := by
  obtain ⟨m, hm, ht⟩ := exists_mem_Ico_zpow hv (by norm_num : (1:ℝ) < 2)
  rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)] at ht
  by_cases eq : (2:ℝ)^m = v
  · refine ⟨m, 3/4*(2:ℚ)^m, Or.inr rfl, ?_⟩
    push_cast
    rw [eq]
    constructor <;> linarith
  · refine ⟨m, (2:ℚ)^m, Or.inl rfl, ?_⟩
    push_cast
    exact ⟨by linarith, lt_of_le_of_ne hm eq⟩

/-- GP.13 and GP.26 with rational objective coefficients. A rational ν in
(σ/2,σ) costs at most a factor 5/4 in this vanishing preparation error. -/
theorem rational_penalty_parameter (variance : ℚ) (hv : 0 < variance) :
    ∃ ν : ℚ, 0 < ν ∧
      (variance : ℝ)/(4*(ν:ℝ))+(ν:ℝ) ≤ 5/4*Real.sqrt (variance:ℝ) := by
  let σ := Real.sqrt (variance:ℝ)
  have vs : 0 < (variance : ℝ) := by exact_mod_cast hv
  have pos : 0 < σ := Real.sqrt_pos.mpr vs
  obtain ⟨_,ν,_,hlo,hhi⟩ := dyadic_between σ pos
  have hn : 0 < (ν:ℝ) := by linarith
  refine ⟨ν, by exact_mod_cast hn, ?_⟩
  have hprod := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 4*(ν:ℝ)-σ by linarith) (sub_nonpos.mpr hhi.le)
  have hs : σ^2 = (variance:ℝ) := Real.sq_sqrt vs.le
  apply (le_sub_iff_add_le).mp
  apply (div_le_iff₀ (by positivity : 0 < 4*(ν:ℝ))).mpr
  nlinarith only [hprod,hs]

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

#print axioms rational_penalty_parameter
#print axioms linked_endpoint
end KMeansGrid
