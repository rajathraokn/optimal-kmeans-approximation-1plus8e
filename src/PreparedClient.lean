import PhysicalSchedule
import PreparedRadius
import ExactFromRounds

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped Classical
noncomputable section

variable [LinearOrder F] [LinearOrder X] [PseudoMetricSpace X]
variable (U : PreparedRun F X Δ) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (S : Schedule Δ h)

def PreparedRun.price (j : X) (f : F) := dist j (U.site f)^2

def Schedule.coefficient (r : ℕ) (_ : X) (I : Finset (Copy F Δ)) :=
  clockCoef ((r:ℝ)*(S.ℓ:ℝ)) (oldMass (1/(Δ:ℝ)) I)

end
end KMeansPhysicalCopies
