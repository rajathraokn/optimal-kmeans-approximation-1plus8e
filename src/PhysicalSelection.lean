import PreparedClient
import RationalSelection

namespace KMeansHistory
end KMeansHistory

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped Classical
noncomputable section

variable [LinearOrder F] [LinearOrder X] [PseudoMetricSpace X]
variable (U : PreparedRun F X Δ) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (S : Schedule Δ h) (b : ℚ)

/-- The selection algorithm carries only the physical state. -/
def PreparedRun.physicalPlan : Plan X (State F X Δ) where
  startState := U.initial
  step r := adaptiveStep (U.geometry d metric) (S.clock r) (fun u G => heavyThreshold b u.active G)
  rounds := S.rounds
  centers := fun u => (physicalCenters U.clients U.initial.old (U.radius d) U.fallback u).image U.site

end
end KMeansPhysicalCopies
