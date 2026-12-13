import CountHistories
import PhysicalTracked

namespace KMeansPhysicalCopies
open KMeansHistory KMeansCountLaw
open scoped Classical
noncomputable section

/-- This is the one-step escape field of the restricted algorithm at the
very same state used by its cost potential. -/
theorem tracked_escape [SamplingOrder F] [Fintype F] (geom : Geometry F) (clock : Clock Δ)
    (b : ℚ) (bp : 0<b) (r initial : ℕ) (T : Tracked F C Δ) (price : C → F → ℝ)
    (coef : C → Finset (Copy F Δ) → ℝ)
    (pp : 0<clock.p) (fp : 0<clock.φ) (lp : 0<clock.ℓ) (small : 8*clock.p*(Δ:ℚ)^2 ≤ clock.φ)
    (good : badAt (fun s : Tracked F C Δ => s.phys.active.card) initial (copyAllowance Δ b) r T = false) :
    let step := trackedStep geom clock (fun s G => heavyThreshold b s.active G) price coef T
    expect step (fun u => if badAt (fun s : Tracked F C Δ => s.phys.active.card)
      initial (copyAllowance Δ b) (r+1) u then 1 else 0) ≤ countRisk Δ b clock.ℓ clock.φ := by
  dsimp only
  apply (bad_next_le _ _ _ _ _ _ good).trans
  let f := fun u : State F C Δ => if T.phys.active.card+copyAllowance Δ b < u.active.card then (1:ℝ) else 0
  change expect _ (fun u : Tracked F C Δ => f u.phys) ≤ _
  rw [tracked_projects,adaptiveStep,tower]
  let L := asHistory (graphLaw T.phys geom clock) (graphOK T.phys geom clock).1
  apply (exp_mono L _ (fun _ => countRisk Δ b clock.ℓ clock.φ) ?_).trans_eq (exp_const ..)
  intro x hx
  exact graph_count T.phys x.2 b bp (clock.withThreshold _) rfl pp fp lp small ((graphOK T.phys geom clock).2 x hx)

#print axioms tracked_escape
end
end KMeansPhysicalCopies
