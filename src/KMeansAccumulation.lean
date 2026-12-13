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

#print axioms initial_coefficient
#print axioms survival_tail
#print axioms expected_client_cost
end KMeansAccumulation
