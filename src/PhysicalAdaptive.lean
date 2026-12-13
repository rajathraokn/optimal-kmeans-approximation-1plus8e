import PhysicalHistories

/-! A heavy threshold can depend on the complete pre-round state and on
the realized dependency graph. Its choice precedes the branch coin. -/
namespace KMeansPhysicalCopies
open scoped BigOperators Classical
noncomputable section
universe u v
variable {F : Type u} {C : Type v} {Δ : ℕ}

def Clock.withThreshold (clock : Clock Δ) (Bth : ℚ) : Clock Δ :=
  {clock with B := Bth}

def adaptiveStep [SamplingOrder F] (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F C Δ → Graph F Δ → ℚ) (S : State F C Δ) : KMeansHistory.Law (State F C Δ) :=
  KMeansHistory.bind (asHistory (graphLaw S geom clock) (graphOK S geom clock).1)
    (fun G => branchStep S G (clock.withThreshold (threshold S G)))

theorem constant_threshold [SamplingOrder F] (geom : Geometry F) (clock : Clock Δ) (S : State F C Δ) :
    adaptiveStep geom clock (fun _ _ => clock.B) S=step geom clock S := rfl

theorem adaptive_survival [SamplingOrder F] (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F C Δ → Graph F Δ → ℚ) (S : State F C Δ) (c : C) :
    KMeansHistory.expect (adaptiveStep geom clock threshold S) (fun T => ((T.old c).card : ℝ)) ≤
      (1-(clock.ℓ:ℝ)/2)*((S.old c).card:ℝ) := by
  rw [adaptiveStep,KMeansHistory.tower]
  calc
    _ ≤ KMeansHistory.expect (asHistory (graphLaw S geom clock) (graphOK S geom clock).1)
      (fun _ => (1-(clock.ℓ:ℝ)/2)*((S.old c).card:ℝ)) := by
      apply KMeansHistory.exp_mono
      intro a ha
      have valid := (graphOK S geom clock).2 a ha
      rw [branchStep,dif_pos valid,KMeansHistory.tower]
      simp only [KMeansHistory.expect,KMeansHistory.expList,KMeansHistory.start,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero,Rat.cast_one,one_mul]
      exact action_survives S a.2 (clock.withThreshold (threshold S a.2)) valid c
    _ = _ := KMeansHistory.exp_const ..

theorem adaptive_horizon [SamplingOrder F] (geom : Geometry F) (clocks : ℕ → Clock Δ)
    (threshold : ℕ → State F C Δ → Graph F Δ → ℚ) (S : State F C Δ) (c : C)
    (ℓ : ℚ) (fixed : ∀ r, (clocks r).ℓ=ℓ) (upper : ℓ≤2) (T : ℕ) :
    KMeansHistory.expect (KMeansHistory.run S (fun r => adaptiveStep geom (clocks r) (threshold r)) T)
        (fun s => ((s.old c).card:ℝ)) ≤ (1-(ℓ:ℝ)/2)^T*((S.old c).card:ℝ) := by
  induction T with
  | zero => simp [KMeansHistory.run,KMeansHistory.expect,KMeansHistory.expList,KMeansHistory.start]
  | succ r ih =>
    rw [KMeansHistory.run,KMeansHistory.tower]
    let L := KMeansHistory.run S (fun r => adaptiveStep geom (clocks r) (threshold r)) r
    have mono := KMeansHistory.exp_mono L
      (fun s => KMeansHistory.expect (adaptiveStep geom (clocks r) (threshold r) s) (fun t => ((t.old c).card:ℝ)))
      (fun s => (1-(ℓ:ℝ)/2)*((s.old c).card:ℝ))
      (fun a _ => by simpa only [fixed r] using adaptive_survival geom (clocks r) (threshold r) a.2 c)
    rw [KMeansHistory.exp_mul] at mono
    have le : (ℓ:ℝ)≤2 := by exact_mod_cast upper
    have scaled := mul_le_mul_of_nonneg_left ih (show 0≤1-(ℓ:ℝ)/2 by linarith)
    rw [pow_succ]
    exact mono.trans (by nlinarith only [scaled])

#print axioms adaptive_horizon
end
end KMeansPhysicalCopies
