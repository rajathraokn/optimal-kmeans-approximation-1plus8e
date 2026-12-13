import PivotHorizon
import CountHistories
import PreparedRestriction

namespace KMeansPhysicalCopies
open KMeansHistory KMeansCountLaw KMeansSupport
open private KMeansPhysicalCopies.selectedActions from PivotPhysical
/-- Evaluate the adaptive threshold by counting outgoing edges in the realized graph. -/
def pivotThreshold {F : Type*} {Δ : ℕ} [DecidableEq (Copy F Δ × Copy F Δ)] (b : ℚ)
    (A : Finset (Copy F Δ)) (G : Graph F Δ) : ℚ :=
  max 1 (b * ∑ h ∈ A, max (1 - ((A.filter (fun i => (i,h) ∈ G)).card : ℚ) / Δ) 0)

theorem pivotThreshold_eq {F : Type*} {Δ : ℕ} [DecidableEq (Copy F Δ × Copy F Δ)] (b : ℚ)
    (A : Finset (Copy F Δ)) (G : Graph F Δ) : pivotThreshold b A G = heavyThreshold b A G := by
  unfold pivotThreshold heavyThreshold imbalance outMass
  congr 2
  apply Finset.sum_congr rfl
  intro h _
  have eq : A.filter (fun i => (i,h) ∈ G) = outgoing A G h := by ext i; simp [outgoing]
  rw [eq]

open scoped Classical
noncomputable section
variable {F C : Type*} {Δ : ℕ} [DecidableEq F] [LinearOrder (Copy F Δ)]

/-- On every admissible draw, all state fields of the executable update agree
with the update used to analyze the physical process. -/
theorem applyDraw_eq_advance (S : State F C Δ) (G : Graph F Δ) (good : admissible S.active G)
    (B : ℚ) (w : Sample F Δ) : applyDraw S B (G,w) = advance S G good B w := by
  have cap := (transition_valid S.active ∅ G B w S.mass (Finset.empty_subset _) good).1
  unfold update at cap
  simp only [applyDraw,effects_eq,refill_eq,keep_eq,dif_pos cap,advance,update,remain]

variable [LinearOrder (Copy F Δ × Copy F Δ)] [LinearOrder (Action F Δ)]

/-- Expand a computed round into its graph draw followed by its conditional action draw. -/
theorem expect_pivotStepWith (geom : Geometry F) (clock : Clock Δ)
    (B : State F C Δ → Graph F Δ → ℚ) (S : State F C Δ) (f : State F C Δ → ℝ) :
    expect (pivotStepWith geom clock B S) f =
      expect (asHistory _ (pivotGraph S.active geom clock S.mass).property.2.1) (fun G =>
        expect (KMeansPhysicalCopies.selectedActions S.active G (clock.withThreshold (B S G))) (fun w =>
          f (applyDraw S (B S G) (G,w)))) := by
  simp only [pivotStepWith,roundSamplesWith,tower,exp_start,Clock.withThreshold]

variable [Fintype F]

/-- The factor 1/2 is the probability of choosing the unbalanced branch. The
balanced branch always stays within the copy allowance. -/
theorem pivot_count_step (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (b : ℚ) (bp : 0 < b) (pp : 0 < clock.p) (fp : 0 < clock.φ) (lp : 0 < clock.ℓ)
    (small : 8 * clock.p * (Δ : ℚ)^2 ≤ clock.φ) :
    expect (pivotStepWith geom clock (fun s G => heavyThreshold b s.active G) S)
      (fun u => if S.active.card + copyAllowance Δ b < u.active.card then 1 else 0) ≤
      countRisk Δ b clock.ℓ clock.φ / 2 := by
  rw [expect_pivotStepWith]
  let L := asHistory _ (pivotGraph S.active geom clock S.mass).property.2.1
  apply (exp_mono L _ (fun _ => countRisk Δ b clock.ℓ clock.φ / 2) ?_).trans_eq (exp_const ..)
  intro a ha
  let G := a.2
  let B := heavyThreshold b S.active G
  let c := clock.withThreshold B
  have good : admissible S.active G := ((pivotGraph_spec S.active geom clock S.mass).2.2.1 a ha).2.1
  let z := pivotBranches S.active G B c.p c.φ c.nonnegative c.boost.1 c.legal
  change expect (KMeansPhysicalCopies.selectedActions S.active G c)
    (fun w => if S.active.card + copyAllowance Δ b < (applyDraw S B (G,w)).active.card then 1 else 0) ≤ _
  simp_rw [applyDraw_eq_advance S G good B]
  exact graph_count_of_moments S G b bp c rfl pp fp lp small good z.val.1 z.val.2
    z.property.1 z.property.2.1 z.property.2.2.2.2.2

/-- Probability that the computed T-round terminal state exceeds its additive
opening budget. The law and all its thresholds are fixed by the input. -/
theorem pivot_count_history (S : State F C Δ) (geom : Geometry F) (clock : ℕ → Clock Δ)
    (b : ℚ) (bp : 0 < b) (T : ℕ) (δ : ℝ) (δn : 0 ≤ δ)
    (par : ∀ r < T, 0 < (clock r).p ∧ 0 < (clock r).φ ∧ 0 < (clock r).ℓ ∧
      8 * (clock r).p * (Δ : ℚ)^2 ≤ (clock r).φ ∧ countRisk Δ b (clock r).ℓ (clock r).φ / 2 ≤ δ) :
    let step := fun r => pivotStepWith geom (clock r) (fun s G => heavyThreshold b s.active G)
    let size := fun s : State F C Δ => s.active.card
    expect (run S step T) (fun s => if badAt size (size S) (copyAllowance Δ b) T s then 1 else 0) ≤ T*δ := by
  apply history_count _ _ _ _ _ _ δn
  intro r hr entry _
  obtain ⟨pp,fp,lp,small,tail⟩ := par r hr
  exact (pivot_count_step entry.2 geom (clock r) b bp pp fp lp small).trans tail

/-- Doubling the former threshold parameter spends at most the prescribed failure
probability, thanks to the half-weight of the unbalanced branch. -/
theorem pivot_schedule_count (S : State F C Δ) (geom : Geometry F) (sched : Schedule Δ h)
    (γ : ℚ) (gp : 0 < γ) :
    let b := sched.threshold (2*γ)
    let step := fun r => pivotStepWith geom (sched.clock r) (fun s G => pivotThreshold b s.active G)
    let size := fun s : State F C Δ => s.active.card
    expect (run S step sched.rounds)
      (fun s => if badAt size (size S) (copyAllowance Δ b) sched.rounds s then 1 else 0) ≤ (γ:ℝ) := by
  let b := sched.threshold (2*γ)
  obtain ⟨bp, risk⟩ := threshold_choice Δ sched.rounds (sched.clock 0).positive
    (2*γ) sched.ℓ sched.φ (by positivity) sched.tick_pos sched.boost_pos
  change 0 < b at bp
  change (sched.rounds:ℝ)*countRisk Δ b sched.ℓ sched.φ ≤ ((2*γ : ℚ):ℝ) at risk
  push_cast at risk
  have nonneg : 0 ≤ countRisk Δ b sched.ℓ sched.φ / 2 := by
    have : 0 < (b:ℝ) := by exact_mod_cast bp
    have : 0 < (sched.ℓ:ℝ) := by exact_mod_cast sched.tick_pos
    unfold countRisk
    positivity
  dsimp only
  simp_rw [pivotThreshold_eq]
  apply (pivot_count_history S geom sched.clock b bp sched.rounds _ nonneg ?_).trans
  · linarith only [risk]
  · intro r hr
    rw [sched.fixed_tick, sched.fixed_boost]
    exact ⟨sched.positive_prob r, sched.boost_pos, sched.tick_pos, sched.count_small r, le_rfl⟩

#print axioms pivotThreshold_eq
#print axioms pivot_schedule_count
#print axioms applyDraw_eq_advance
#print axioms expect_pivotStepWith
#print axioms pivot_count_step
#print axioms pivot_count_history
end
end KMeansPhysicalCopies
