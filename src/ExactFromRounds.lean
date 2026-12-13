import RestrictedRun

namespace KMeansHistory
open KMeansBudget

/-- State-local obligations for a single client. The potential and the
surviving fraction may both depend on the round and on the reached state. -/
structure ClientWitness (P : Plan X σ) (cost : σ → ℝ) (V floor h : ℝ) where
  pot : ℕ → σ → ℝ
  alive : ℕ → σ → ℝ
  l : ℝ
  Λ : ℝ
  Δ : ℝ
  radius : ℝ
  rateV : ℝ
  rateR : ℝ
  v_nonneg : 0 ≤ V
  radius_nonneg : 0 ≤ radius
  rates : 0 ≤ rateV ∧ 0 ≤ rateR
  step_le : l ≤ 1
  horizon : Λ ≤ (P.rounds:ℝ)*l ∧ (P.rounds:ℝ)*l ≤ Λ+1
  horizon_nonneg : 0 ≤ Λ
  radius_bound : radius ≤ Δ*V+floor
  initial : pot 0 P.startState = KMeansAccumulation.initialCoefficient*V
  mass : alive 0 P.startState ≤ 1
  drift : ∀ r < P.rounds, ∀ b ∈ (run P.startState P.step r).atoms,
    expect (P.step r b.2) (pot (r+1)) ≤ pot r b.2+l*(rateV*V+rateR*radius)
  survive : ∀ r < P.rounds, ∀ b ∈ (run P.startState P.step r).atoms,
    expect (P.step r b.2) (alive (r+1)) ≤ (1-l/2)*alive r b.2
  terminal : ∀ b ∈ P.finalLaw.atoms, cost b.2 ≤ pot P.rounds b.2+25*radius*alive P.rounds b.2
  time_error : (Λ+1)*rateV+(Λ+1)*rateR*Δ+25*Δ*Real.exp (-Λ/2) ≤ h
  floor_error : (Λ+1)*rateR+25*Real.exp (-Λ/2) ≤ h

theorem ClientWitness.bound {P : Plan X σ} {cost : σ → ℝ} {V floor h : ℝ}
    (w : ClientWitness P cost V floor h) (hf : 0 ≤ floor) :
    expect P.finalLaw cost ≤ (1+8/Real.exp 1+h)*V+h*floor := by
  have cmp := client_rounds P.startState P.step P.rounds w.pot w.alive cost w.l w.Λ V w.Δ
    w.radius floor w.rateV w.rateR w.v_nonneg w.radius_nonneg w.rates.1 w.rates.2
    w.step_le w.horizon.1 w.horizon.2 w.horizon_nonneg w.radius_bound w.initial w.mass
    w.drift w.survive w.terminal
  apply cmp.trans
  linarith only [mul_le_mul_of_nonneg_right w.time_error w.v_nonneg,
    mul_le_mul_of_nonneg_right w.floor_error hf]

/-- These witnesses are independent of any reference set O. -/
structure RestrictionWitness [DecidableEq X] (P : Plan X σ) (d : X → X → ℚ)
    (C G : Finset X) (k c : ℕ) (h : ℝ) where
  α : X → ℚ
  μ : X → ℚ
  rent : ℚ
  initial : X → ℝ
  frac : X → ℝ
  floor : ℝ
  δ : ℝ
  bad : ℕ → σ → Bool
  checked : dualCheck d C G α μ rent = true
  dual_nonneg : 0 ≤ dualValue C G k α μ rent
  floor_nonneg : 0 ≤ floor
  lp : ∑ j ∈ C, frac j ≤ (dualValue C G k α μ rent:ℝ)
  frac_nonneg : ∀ j ∈ C, 0 ≤ frac j
  grid : ∑ j ∈ C, initial j ≤ (1+h)*∑ j ∈ C, max (frac j) floor
  floor_bound : C.card*floor ≤ h*(dualValue C G k α μ rent:ℝ)
  risk : 0 ≤ δ
  risk_budget : (P.rounds:ℝ)*δ ≤ h
  start_ok : bad 0 P.startState = false
  escape : ∀ r < P.rounds, ∀ b ∈ (run P.startState P.step r).atoms, bad r b.2 = false →
    expect (P.step r b.2) (fun u => if bad (r+1) u then 1 else 0) ≤ δ
  terminal : ∀ b ∈ P.finalLaw.atoms, bad P.rounds b.2 = false → P.eligible G k c b.2 = true
  client : ∀ j ∈ C, ClientWitness P (fun u => (clientCost d j (P.centers u):ℝ)) (initial j) floor h

theorem exact_from_rounds [DecidableEq X] [PseudoMetricSpace X]
    (d : X → X → ℚ) (metric : ∀ i j, (d i j : ℝ) = dist i j)
    (C F : Finset X) (k c : ℕ) (ε h : ℝ) (he : 0 < ε) (hh : 0 ≤ h) (h1 : h < 1)
    (tol : (((1+8/Real.exp 1)+h)*(1+h)^2+h^2)/(1-h) ≤ 1+8/Real.exp 1+ε/2)
    (P : Finset X → Plan X σ)
    (w : ∀ G ⊆ F, k ≤ G.card → RestrictionWitness (P G) d C G k c h) :
    let runG := fun G => (P G).selected d C G k c
    let S := exactOutput C F runG k (searchParameter (1+8/Real.exp 1+ε/2) (ε/2) c) c
    ∀ O ⊆ F, O.Nonempty → O.card=k →
      S ⊆ F ∧ S.card=k ∧ S.Nonempty ∧ (rationalCost d C S:ℝ) ≤
        (1+8/Real.exp 1+ε)*(rationalCost d C O:ℝ) := by
  dsimp only
  intro O oF hO ko
  obtain ⟨sub,card,ns,cmp⟩ := exact_budget_from_pseudo C F k c ε he
    (fun G => (P G).selected d C G k c) (by
      intro G gF Q qG nq cq
      have W := w G gF (cq ▸ Finset.card_le_card qG)
      obtain ⟨n,s,size,bound⟩ := selected_from_means (P G) d C G Q k c W.α W.μ W.rent
        W.initial W.frac W.floor _ ε h W.δ W.bad nq qG cq W.checked W.dual_nonneg
        W.floor_nonneg (by positivity) he hh h1 tol W.lp W.frac_nonneg W.grid W.floor_bound
        W.risk W.risk_budget W.start_ok W.escape W.terminal (fun j hj => (W.client j hj).bound W.floor_nonneg)
      rw [rationalCost_eq d metric _ _ n,rationalCost_eq d metric _ _ nq] at bound
      exact ⟨n,s,size,bound⟩) O oF hO ko
  rw [← rationalCost_eq d metric _ _ ns,← rationalCost_eq d metric _ _ hO] at cmp
  exact ⟨sub,card,ns,cmp⟩

#print axioms exact_from_rounds
end KMeansHistory
