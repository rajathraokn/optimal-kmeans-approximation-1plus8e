import FiniteHistory

namespace KMeansHistory

theorem exp_sum (l : Law σ) (C : Finset X) (v : X → σ → ℝ) :
    expect l (fun s => ∑ j ∈ C, v j s) = ∑ j ∈ C, expect l (v j) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [exp_const]
  | insert j C hj ih =>
    simp only [Finset.sum_insert hj]
    rw [exp_add, ih]

theorem exp_start (s : σ) (f : σ → ℝ) : expect (start s) f = f s := by
  simp [expect,start,expList]

/-- From a conditional potential/survival estimate at each reached history,
deduce (31) for the actual T-round list of rationally weighted leaves. -/
theorem client_rounds (s : σ) (step : ℕ → σ → Law σ) (T : ℕ)
    (pot alive : ℕ → σ → ℝ) (cost : σ → ℝ)
    (l Λ V Δ radius floor rateV rateR : ℝ)
    (hV : 0 ≤ V) (hR : 0 ≤ radius) (hv : 0 ≤ rateV) (hr : 0 ≤ rateR)
    (hl : l ≤ 1) (clockLo : Λ ≤ (T:ℝ)*l) (clockHi : (T:ℝ)*l ≤ Λ+1) (hΛ : 0 ≤ Λ)
    (rad : radius ≤ Δ*V+floor)
    (initial : pot 0 s = KMeansAccumulation.initialCoefficient*V) (mass : alive 0 s ≤ 1)
    (drift : ∀ r < T, ∀ a ∈ (run s step r).atoms,
      expect (step r a.2) (pot (r+1)) ≤ pot r a.2+l*(rateV*V+rateR*radius))
    (survive : ∀ r < T, ∀ a ∈ (run s step r).atoms,
      expect (step r a.2) (alive (r+1)) ≤ (1-l/2)*alive r a.2)
    (finish : ∀ a ∈ (run s step T).atoms, cost a.2 ≤ pot T a.2+25*radius*alive T a.2) :
    expect (run s step T) cost ≤
      (1+8/Real.exp 1+(Λ+1)*rateV+(Λ+1)*rateR*Δ+25*Δ*Real.exp (-Λ/2))*V
      + ((Λ+1)*rateR+25*Real.exp (-Λ/2))*floor := by
  apply KMeansAccumulation.expected_client_cost
    (fun r => expect (run s step r) (pot r)) (fun r => expect (run s step r) (alive r))
    T l Λ V Δ radius floor rateV rateR _ hV hR hv hr hl clockLo clockHi hΛ rad
  · simpa only [run,exp_start] using initial
  · simpa only [run,exp_start] using mass
  · intro r hr
    rw [run,tower,← exp_const (run s step r) (l*(rateV*V+rateR*radius)),← exp_add]
    exact exp_mono _ _ _ (drift r hr)
  · intro r hr
    rw [run,tower,← exp_mul]
    exact exp_mono _ _ _ (survive r hr)
  · rw [← exp_mul,← exp_add]
    exact exp_mono _ _ _ finish

end KMeansHistory
