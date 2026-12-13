import PhysicalRows
import PhysicalCenters
import RemovalFacts

namespace KMeansPhysicalCopies
open KMeansHistory KMeansCompletion
open scoped Classical
noncomputable section

def hasBackup [PseudoMetricSpace X] (N : Finset (Copy F Δ)) (j : J) (client : X)
    (site : F → X) (R : ℝ) (T : Tracked F J Δ) : Prop :=
  (T.phys.old j = N ∧ T.alive j=N) ∨ ∃ f ∈ fullSites T.phys.active, dist client (site f) ≤ 5*R

end
end KMeansPhysicalCopies
