import OpenAIHistorySurvival
import CountHistories

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansCountLaw KMeansOpeningCount KMeansRounding
open OAI.MetricKMedian.RationalPhysicalKernel (enumeration copyOrder)
open scoped Classical
noncomputable section
variable {m d : ℕ} {C : Type}
local instance : LinearOrder (Copy (Fin m) d) := copyOrder

theorem count_step (geom : Geometry (Fin m)) (clock : Clock d) (S : State (Fin m) C d)
    (b : ℚ) (bp : 0 < b) (pp : 0 < clock.p) (fp : 0 < clock.φ) (lp : 0 < clock.ℓ)
    (small : 8 * clock.p * (d : ℚ)^2 ≤ clock.φ) :
    expect (step geom clock (fun s G => heavyThreshold b s.active G) S)
      (fun u => if S.active.card + copyAllowance d b < u.active.card then 1 else 0) ≤
      countRisk d b clock.ℓ clock.φ / 2 := by
  let cert := openAIGraphLaw_spec S.active geom clock S.mass (enumeration S.active)
  rw [step,tower]
  apply (exp_mono (asHistory (graph geom clock S) cert.1) _
    (fun _ => countRisk d b clock.ℓ clock.φ / 2) ?_).trans_eq (exp_const ..)
  intro a ha
  let G := a.2
  let B := heavyThreshold b S.active G
  let c := clock.withThreshold B
  have good : admissible S.active G := (cert.2.2.1 a ha).2.1
  let x := input clock S G
  have mom := FullBranches.moments x B
  rw [tower]
  simp only [exp_start]
  change expect (actions clock S G) (fun w => if S.active.card + copyAllowance d b <
    (applyDraw S B (G,w)).active.card then 1 else 0) ≤ _
  simp_rw [applyDraw_eq_advance S G good B]
  exact graph_count_of_moments S G b bp c rfl pp fp lp small good (FullBranches.blaw x)
    (FullBranches.ulaw x) mom.1 mom.2.1 mom.2.2.2.2.2

theorem count_horizon (geom : Geometry (Fin m)) (clocks : ℕ → Clock d) (S : State (Fin m) C d)
    (b : ℚ) (bp : 0<b) (T : ℕ) (δ : ℝ) (δn : 0 ≤ δ)
    (par : ∀ r<T, 0<(clocks r).p ∧ 0<(clocks r).φ ∧ 0<(clocks r).ℓ ∧
      8*(clocks r).p*(d:ℚ)^2 ≤ (clocks r).φ ∧ countRisk d b (clocks r).ℓ (clocks r).φ / 2 ≤ δ) :
    let k := fun r => step geom (clocks r) (fun s G => heavyThreshold b s.active G)
    let size := fun s : State (Fin m) C d => s.active.card
    expect (run S k T) (fun s => if badAt size (size S) (copyAllowance d b) T s then 1 else 0) ≤ T*δ := by
  apply history_count _ _ _ _ _ _ δn
  intro r hr entry _
  obtain ⟨pp,fp,lp,small,limit⟩ := par r hr
  exact (count_step geom (clocks r) entry.2 b bp pp fp lp small).trans limit

#print axioms count_horizon
end
end KMeansPhysicalCopies.GeneratedHistory
