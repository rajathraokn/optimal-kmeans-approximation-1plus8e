import PreparedClient
import LPRestricted

namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP KMeansCountLaw
open scoped Classical
noncomputable section

def Schedule.threshold (S : Schedule Δ h) (γ : ℚ) : ℚ :=
  γ*S.ℓ*S.φ^2/(48*(Δ:ℚ)^4*(S.rounds+1))

def Schedule.allowance (S : Schedule Δ h) (γ : ℚ) : ℕ :=
  3+S.rounds*copyAllowance Δ (S.threshold γ)

variable [Fintype F] [LinearOrder F] [LinearOrder X] [PseudoMetricSpace X]

end
end KMeansPhysicalCopies
