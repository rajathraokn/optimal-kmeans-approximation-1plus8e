import RoundCount

namespace KMeansPhysicalCopies
open KMeansHistory KMeansCountLaw KMeansOpeningCount KMeansSupport
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} [Fintype F] {C : Type*} {Δ : ℕ}

private theorem halfExp {T : Type*} (L : KMeansSupport.Law T) (f : T → ℝ) :
    (L.map (fun x => ((x.1:ℝ)/2)*f x.2)).sum = expList L f/2 := by
  induction L with
  | nil => simp [expList]
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,exp_cons,ih]; ring

theorem exp_mix (b : KMeansSupport.Law X) (u : KMeansSupport.Law Y) (vb : IsLaw b)
    (vu : IsLaw u) (f : X ⊕ Y → ℝ) :
    expect (asHistory (mixBranches b u) (mix_valid b u vb vu)) f =
      (expect (asHistory b vb) (f ∘ Sum.inl)+expect (asHistory u vu) (f ∘ Sum.inr))/2 := by
  change expList (mixBranches b u) f = (expList b _+expList u _)/2
  simp only [mixBranches,expList,List.map_append,List.map_map,Function.comp_def,List.sum_append,Rat.cast_div,Rat.cast_ofNat]
  change (b.map (fun x => ((x.1:ℝ)/2)*f (.inl x.2))).sum+
    (u.map (fun x => ((x.1:ℝ)/2)*f (.inr x.2))).sum = _
  rw [halfExp b (fun x => f (.inl x)),halfExp u (fun x => f (.inr x))]
  dsimp only [expList]; ring

def countRisk (Δ : ℕ) (b l φ : ℚ) : ℝ := 48*(Δ:ℝ)^4*b/((l:ℝ)*φ^2)

/-- The fair balanced branch cannot exceed the allowance. Only the unbalanced
branch spends any of the fourth-moment tail budget. -/
theorem graph_count_of_moments (S : State F C Δ) (G : Graph F Δ) (b : ℚ) (bp : 0<b)
    (clock : Clock Δ) (useB : clock.B=heavyThreshold b S.active G)
    (pp : 0<clock.p) (fp : 0<clock.φ) (lp : 0<clock.ℓ) (small : 8*clock.p*(Δ:ℚ)^2 ≤ clock.φ)
    (good : admissible S.active G)
    (Lb : KMeansSupport.Law (Finset (Copy F Δ))) (Lu : KMeansSupport.Law (Finset (Action F Δ)))
    (vb : IsLaw Lb) (vu : IsLaw Lu)
    (mom : ∀ H ⊆ unbalanced S.active G clock.B, H.card ≤ 4 →
      mean Lu (hit H) = ∏ e ∈ H, triggerProb S.active G clock.p clock.φ e) :
    expect (asHistory (mixBranches Lb Lu) (mix_valid _ _ vb vu))
      (fun w => if S.active.card+copyAllowance Δ b < (update S.active G clock.B w).card
        then 1 else 0) ≤ countRisk Δ b clock.ℓ clock.φ / 2 := by
  let A := S.active
  let K := copyAllowance Δ b
  let D := imbalance A G
  let B := heavyThreshold b A G
  have B1 : 1≤B := le_max_left ..
  have hb : clock.B = heavyThreshold b A G := useB
  let gate := fun w => if A.card+K < (update A G clock.B w).card then (1:ℝ) else 0
  have bal : expect (asHistory Lb vb) (gate ∘ Sum.inl) ≤ 0 := by
    rw [← exp_const (asHistory Lb vb) 0]
    apply exp_mono
    intro x _
    have n := (balanced_mass A G clock.B x.2).trans (Nat.add_le_add_left
      (useB ▸ forced_allowance A G b bp clock.positive (fun i hi => (good i hi).1)) A.card)
    exact le_of_eq (ite_eq_right (not_lt_of_ge n))
  have δ : 0≤countRisk Δ b clock.ℓ clock.φ := by
    dsimp [countRisk]; positivity
  have unb : expect (asHistory Lu vu) (gate ∘ Sum.inr) ≤ countRisk Δ b clock.ℓ clock.φ := by
    by_cases large : 1≤b*D
    · have h := large_imbalance_tail A G clock.p clock.φ b clock.ℓ clock.positive pp fp clock.boost.2 bp lp
        clock.rate clock.legal small (fun i hi => (good i hi).1) large Lu vu (by intro H sub card; exact mom H (hb ▸ sub) card)
      apply le_trans _ h
      apply exp_mono
      intro x _
      dsimp only [Function.comp_apply,gate]
      by_cases fail : A.card+K < (update A G clock.B (.inr x.2)).card
      · have pos := unbalanced_flag A G b bp clock.positive (fun i hi => (good i hi).1) x.2 (useB ▸ fail)
        simp only [ite_eq_left fail,ite_eq_left pos,le_refl]
      · simp only [ite_eq_right fail]; split <;> norm_num
    · apply le_trans _ δ
      rw [← exp_const (asHistory Lu vu) 0]
      apply exp_mono
      intro x _
      have d := unbalanced_deterministic A G clock.B (useB ▸ B1) x.2
      have pay := small_allowance A G b bp clock.positive (fun i hi => (good i hi).1) (le_of_not_ge large)
      exact le_of_eq (ite_eq_right (not_lt_of_ge (d.trans (Nat.add_le_add_left pay _))))
  change expect (asHistory (mixBranches Lb Lu) (mix_valid _ _ vb vu)) gate ≤ _
  rw [exp_mix Lb Lu vb vu]
  linarith only [bal,unb]

theorem graph_count [SamplingOrder F] (S : State F C Δ) (G : Graph F Δ) (b : ℚ) (bp : 0<b)
    (clock : Clock Δ) (useB : clock.B=heavyThreshold b S.active G)
    (pp : 0<clock.p) (fp : 0<clock.φ) (lp : 0<clock.ℓ) (small : 8*clock.p*(Δ:ℚ)^2 ≤ clock.φ)
    (good : admissible S.active G) :
    expect (branchStep S G clock) (fun u =>
      if S.active.card+copyAllowance Δ b < u.active.card then 1 else 0) ≤ countRisk Δ b clock.ℓ clock.φ := by
  let z := orderedBranches S.active G clock
  have bd := graph_count_of_moments S G b bp clock useB pp fp lp small good
    z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2.2.2.2
  rw [branchStep,dite_eq_left good,tower]
  simp only [exp_start]
  have nn : 0 ≤ countRisk Δ b clock.ℓ clock.φ := by unfold countRisk; positivity
  exact bd.trans (by linarith)

/-- The clock and the threshold used by sampling may change at each reached round. -/
theorem physical_count [SamplingOrder F] (geom : Geometry F) (clock : ℕ → Clock Δ) (S : State F C Δ)
    (b : ℚ) (bp : 0<b) (T : ℕ) (δ : ℝ) (δn : 0≤δ)
    (par : ∀ r<T, 0<(clock r).p ∧ 0<(clock r).φ ∧ 0<(clock r).ℓ ∧
      8*(clock r).p*(Δ:ℚ)^2 ≤ (clock r).φ ∧ countRisk Δ b (clock r).ℓ (clock r).φ ≤ δ) :
    let step := fun r => adaptiveStep geom (clock r) (fun s G => heavyThreshold b s.active G)
    let size := fun s : State F C Δ => s.active.card
    expect (run S step T) (fun s => if badAt size (size S) (copyAllowance Δ b) T s then 1 else 0)
      ≤ T*δ := by
  apply history_count _ _ _ _ _ _ δn
  intro r hr entry _
  rw [adaptiveStep,tower,← exp_const (asHistory _ (graphOK entry.2 geom (clock r)).1) δ]
  apply exp_mono
  intro a ha
  obtain ⟨pp,fp,lp,small,pay⟩ := par r hr
  exact (graph_count entry.2 a.2 b bp ((clock r).withThreshold _) rfl pp fp lp small
    ((graphOK entry.2 geom (clock r)).2 a ha)).trans pay

theorem threshold_choice (Δ T : ℕ) (dpos : 0<Δ) (γ l φ : ℚ) (gp : 0<γ) (lp : 0<l) (fp : 0<φ) :
    let b := γ*l*φ^2/(48*(Δ:ℚ)^4*(T+1))
    0<b ∧ T*countRisk Δ b l φ ≤ (γ:ℝ) := by
  dsimp only
  constructor
  · positivity
  · have gpR : (0:ℝ)<γ := by exact_mod_cast gp
    have dR : (0:ℝ)<Δ := by exact_mod_cast dpos
    have lpR : (0:ℝ)<l := by exact_mod_cast lp
    have fR : (0:ℝ)<φ := by exact_mod_cast fp
    calc
      _ = ((T:ℝ)/((T:ℝ)+1))*(γ:ℝ) := by
        dsimp only [countRisk]; push_cast
        field_simp
      _ ≤ 1*(γ:ℝ) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) gpR.le
      _ = _ := one_mul _

theorem count_terminal (Δ k T K initial final n : ℕ) (dp : 0<Δ)
    (start : initial ≤ k*Δ+3) (finish : final ≤ initial+T*K) (packing : n*Δ ≤ final) :
    n ≤ k+(3+T*K) := by
  by_contra! h
  have hh := Nat.mul_le_mul_right Δ h
  rw [Nat.succ_mul,Nat.add_mul] at hh
  have q : 3+T*K ≤ (3+T*K)*Δ := by simpa using Nat.mul_le_mul_left (3+T*K) dp
  omega

#print axioms physical_count
#print axioms threshold_choice
end
end KMeansPhysicalCopies
