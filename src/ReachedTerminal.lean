import CompletedPlan
import TerminalCost
import PhysicalTimeAdvance

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped Classical
noncomputable section

/-- Equation (12) in the terminal field of the conditional approximation
theorem. The centers, cap, clock coefficient, and surviving mass are all
evaluated on the same atom of the physical plan. -/
theorem reached_terminal [LinearOrder F] [LinearOrder J] [PseudoMetricSpace X] [DecidableEq X]
    (geom : Geometry F) (site : F → X) (metricF : ∀ i j, (geom.d i j:ℝ)=dist (site i) (site j))
    (clock : ℕ → Clock Δ) (b : ℚ) (T : ℕ) (s : State F J Δ)
    (C : Finset J) (R : J → ℚ) (fallback : F) (client : J → X)
    (coef : ℕ → J → Finset (Copy F Δ) → ℝ) (d : X → X → ℚ)
    (metric : ∀ i j, (d i j:ℝ)=dist i j) (dp : 0<Δ)
    (size : ∀ j ∈ C, (s.old j).card=Δ)
    (near : ∀ j ∈ C, ∀ h ∈ s.old j, dist (client j) (site h.1)≤(R j:ℝ))
    (j : J) (hj : j ∈ C) (t R' : ℝ) (ht : 0≤t) (r0 : 0≤R j) (rr : (R j:ℝ)≤R') :
    let price := fun j f => dist (client j) (site f)^2
    let P := completedPlan geom site clock b T s C R fallback price coef
    let g := 1/(Δ:ℝ)
    ∀ x ∈ P.finalLaw.atoms,
      let I := x.2.alive j
      let cap := physicalCap x.2.phys.active (25*R'^2) (price j)
      (clientCost d (client j) (P.centers x.2):ℝ) ≤
        clockValue t g cap (fun h => price j h.1) I+25*R'^2*oldMass g I := by
  let price := fun j f => dist (client j) (site f)^2
  let threshold := fun (_:ℕ) (u : State F J Δ) G => heavyThreshold b u.active G
  dsimp only
  intro x hx
  obtain ⟨sub,backup⟩ := protected_history geom site metricF clock threshold s price coef j
    (client j) (R j) (size j hj) (near j hj) T x hx
  let I := x.2.alive j
  let y := oldMass (1/(Δ:ℝ)) I
  have y0 : 0≤y := mul_nonneg (by positivity) (Nat.cast_nonneg I.card)
  have ranges := clock_ranges t ht
  have beta : 0 ≤ KMeansClock.B (xclock t) := le_trans (by positivity) ranges.2.2.1
  have pos : 0≤clockCoef t y := by
    rw [clock_formula]
    linarith only [ranges.1,mul_nonneg beta y0]
  exact terminal_cost C s.old R fallback x.2 dp size site client d metric near j hj
    (clockCoef t y) R' pos r0 rr sub backup

#print axioms reached_terminal
end
end KMeansPhysicalCopies
