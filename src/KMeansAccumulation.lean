import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! The finite-horizon part of the metric k-means manuscript, (29)–(31).
F and Y denote unconditional expectations at the given round. The inputs
to the final theorem are inequalities per round, plus the terminal completion
estimate. No assumption gives the final expected cost bound. -/

namespace KMeansAccumulation

/-- Only the positive-clock branch of I is needed at x = 1. -/
noncomputable def initialCoefficient : ℝ :=
  1 + 8*(1-(1-Real.exp (-1:ℝ))/1)

theorem initial_coefficient : initialCoefficient = 1 + 8 / Real.exp 1 := by
  unfold initialCoefficient
  rw [Real.exp_neg]
  ring

private theorem telescoping (F : ℕ → ℝ) (T : ℕ) (u : ℝ)
    (step : ∀ r < T, F (r+1) ≤ F r + u) : F T ≤ F 0 + T*u := by
  induction T with
  | zero => simp
  | succ t ih =>
    have prev := ih (fun r hr => step r (Nat.lt_trans hr (Nat.lt_succ_self t)))
    have last := step t (Nat.lt_succ_self t)
    push_cast
    linarith

/-- A per-round survival estimate at the actual finite horizon implies the
exponential tail, also at horizon zero. -/
theorem survival_tail (Y : ℕ → ℝ) (T : ℕ) (step Λ : ℝ)
    (hstep : step ≤ 1) (hclock : Λ ≤ (T:ℝ)*step) (hinit : Y 0 ≤ 1)
    (hs : ∀ r < T, Y (r+1) ≤ (1-step/2)*Y r) : Y T ≤ Real.exp (-Λ/2) := by
  have ha : 0 ≤ 1-step/2 := by linarith
  have power : ∀ t ≤ T, Y t ≤ (1-step/2)^t := by
    intro t
    induction t with
    | zero => simpa using fun (_ : 0 ≤ T) => hinit
    | succ r ih =>
      intro hr
      have prev := ih (by omega)
      calc
        Y (r+1) ≤ (1-step/2)*Y r := hs r (by omega)
        _ ≤ (1-step/2)*(1-step/2)^r := mul_le_mul_of_nonneg_left prev ha
        _ = _ := by ring
  have he : 1-step/2 ≤ Real.exp (-step/2) := by linarith only [Real.add_one_le_exp (-step/2)]
  calc
    Y T ≤ (1-step/2)^T := power T le_rfl
    _ ≤ (Real.exp (-step/2))^T := pow_le_pow_left₀ ha he T
    _ = Real.exp ((T:ℝ)*(-step/2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Equation (31). 'rateV' corresponds to 4g + Cζ and 'rateR' to
C_Δ(φ+ℓ). 'radiusSq' and 'floorSq' are R'² and ρ₀². -/
theorem expected_client_cost (F Y : ℕ → ℝ) (T : ℕ)
    (step Λ V₀ Δ radiusSq floorSq rateV rateR terminalCost : ℝ)
    (hV : 0 ≤ V₀) (hR : 0 ≤ radiusSq) (hv : 0 ≤ rateV) (hr : 0 ≤ rateR)
    (hstep : step ≤ 1) (clockLo : Λ ≤ (T:ℝ)*step)
    (clockHi : (T:ℝ)*step ≤ Λ+1) (hΛ : 0 ≤ Λ)
    (radius : radiusSq ≤ Δ*V₀+floorSq)
    (initial : F 0 = initialCoefficient*V₀) (alive : Y 0 ≤ 1)
    (drift : ∀ r < T, F (r+1) ≤ F r + step*(rateV*V₀+rateR*radiusSq))
    (survival : ∀ r < T, Y (r+1) ≤ (1-step/2)*Y r)
    (completion : terminalCost ≤ F T+25*radiusSq*Y T) :
    terminalCost ≤
      (1+8/Real.exp 1+(Λ+1)*rateV+(Λ+1)*rateR*Δ+25*Δ*Real.exp (-Λ/2))*V₀
      + ((Λ+1)*rateR+25*Real.exp (-Λ/2))*floorSq := by
  have hs := survival_tail Y T step Λ hstep clockLo alive survival
  have hf := telescoping F T _ drift
  rw [initial, initial_coefficient] at hf
  have hrate : 0 ≤ rateV*V₀+rateR*radiusSq := by positivity
  have hT := mul_le_mul_of_nonneg_right clockHi hrate
  have htail := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 25*radiusSq)
  have hweight : 0 ≤ (Λ+1)*rateR+25*Real.exp (-Λ/2) := by positivity
  have hw := mul_le_mul_of_nonneg_left radius hweight
  nlinarith only [completion, hf, hT, htail, hw]

/-- Passing from a finite rounding law to an actual positive-weight leaf
meeting the count bound. Zero-weight leaves cannot be used as witnesses. -/
theorem exists_successful_leaf {ι : Type*} (all good : Finset ι) (wt cost : ι → ℝ)
    (hsub : good ⊆ all) (hw : ∀ i ∈ all, 0 ≤ wt i) (hc : ∀ i ∈ all, 0 ≤ cost i)
    (p budget : ℝ) (hp : 0 < p) (hbudget : 0 ≤ budget)
    (hmass : p ≤ ∑ i ∈ good, wt i) (hexp : (∑ i ∈ all, wt i*cost i) ≤ budget) :
    ∃ i ∈ good, 0 < wt i ∧ cost i ≤ budget/p := by
  classical
  by_contra! hbad
  have hpos : ∃ i ∈ good, 0 < wt i := by
    by_contra! hn
    have hz : (∑ i ∈ good, wt i) ≤ 0 := Finset.sum_nonpos hn
    linarith
  obtain ⟨i, hi, hwi⟩ := hpos
  have hall (j) (hj : j ∈ good) : wt j*(budget/p) ≤ wt j*cost j := by
    rcases eq_or_lt_of_le (hw j (hsub hj)) with hz | hplus
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (hbad j hj hplus).le hplus.le
  have hstrict : (∑ j ∈ good, wt j*(budget/p)) < ∑ j ∈ good, wt j*cost j :=
    Finset.sum_lt_sum hall ⟨i, hi, mul_lt_mul_of_pos_left (hbad i hi hwi) hwi⟩
  have htotal := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j hj _ => mul_nonneg (hw j hj) (hc j hj))
  rw [← Finset.sum_mul] at hstrict
  have hlo := mul_le_mul_of_nonneg_right hmass (div_nonneg hbudget hp.le)
  have heq : p*(budget/p) = budget := by field_simp
  linarith

#print axioms initial_coefficient
#print axioms survival_tail
#print axioms expected_client_cost
#print axioms exists_successful_leaf
end KMeansAccumulation
