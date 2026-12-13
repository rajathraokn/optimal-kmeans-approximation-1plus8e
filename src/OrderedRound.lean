import PivotCount
import PhysicalSelection

namespace KMeansPhysicalCopies
open KMeansHistory KMeansSupport
variable {F C : Type*} {Δ : ℕ} [LinearOrder F]
local instance : LinearOrder (Copy F Δ) := lexOrder F (Fin Δ)

private theorem law_ext {X : Type*} {L M : KMeansHistory.Law X} (h : L.atoms = M.atoms) : L = M := by
  cases L; cases M; congr

private theorem bind_eq_on {X Y : Type*} (L : KMeansHistory.Law X) (f g : X → KMeansHistory.Law Y)
    (agree : ∀ a ∈ L.atoms, f a.2 = g a.2) : bind L f = bind L g := by
  apply law_ext
  apply List.flatMap_congr
  intro a ha
  rw [agree a ha]

/-- Enumerate graphs and their actions under lexicographic pivoting. The state
update is total, including on input draws outside the support of the sampler. -/
def orderedRound (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F C Δ → Graph F Δ → ℚ) : KMeansHistory.Law (State F C Δ) :=
  let M := orderedGraph S.active geom clock S.mass
  bind (asHistory M.val M.property.2.1) fun G =>
    let B := threshold S G
    let z := orderedBranches S.active G (clock.withThreshold B)
    bind (asHistory (mixBranches z.val.1 z.val.2) (mix_valid _ _ z.property.1 z.property.2.1))
      fun w => start (applyDraw S B (G,w))

/-- The existing cost and opening-count analyses apply to exactly these weighted
histories, including their order and any repeated terminal states. -/
theorem orderedRound_eq (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F C Δ → Graph F Δ → ℚ) :
    orderedRound S geom clock threshold = adaptiveStep geom clock threshold S := by
  unfold orderedRound adaptiveStep
  apply bind_eq_on
  intro a ha
  have good := (graphOK S geom clock).2 a ha
  rw [branchStep,dite_eq_left good]
  apply bind_eq_on
  intro w _
  rw [applyDraw_eq_advance S a.2 good (threshold S a.2)]
  rfl

/-- Use only rational state data and the realized graph to enumerate every round
of the opening-limited history law. -/
def orderedRun (S : State F C Δ) (geom : Geometry F) (clock : ℕ → Clock Δ) (b : ℚ) (T : ℕ) :=
  run S (fun r s => orderedRound s geom (clock r) (fun u G => pivotThreshold b u.active G)) T

theorem orderedRun_eq (S : State F C Δ) (geom : Geometry F) (clock : ℕ → Clock Δ) (b : ℚ) (T : ℕ) :
    orderedRun S geom clock b T =
      run S (fun r => adaptiveStep geom (clock r) (fun u G => heavyThreshold b u.active G)) T := by
  unfold orderedRun
  simp_rw [pivotThreshold_eq, orderedRound_eq]

#print axioms orderedRound_eq
#print axioms orderedRun_eq
end KMeansPhysicalCopies
