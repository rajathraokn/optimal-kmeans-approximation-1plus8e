import ClaudeRestrictedGridLemmas
import PreparedAccuracy
import GridRun
import FiniteLabels
import PreparedExact
import PreparedFromActivations
import LPRawCosts
import PenaltyCosts
import SettledBudget
import CountStatistics
import LPDuality
import PhysicalSelection
import RationalAlgorithm
import EncodedSearchSize

namespace KMeansHistory
open KMeansPhysicalCopies KMeansLP
open scoped Classical
noncomputable section

/-- A single family of bounded-size grids, fixed for the input before comparing
with any competitor. Non-hard restrictions may use the empty label type. -/
structure MetricInput.BudgetedGrids (I : MetricInput) (E : FixedAccuracy ε) where
  count : Finset (Fin I.n) → ℕ
  bound : ∀ G, count G ≤ I.k * 2^E.exponent + 4
  build : I.GridBuilder E (fun G => Fin (count G))

end
end KMeansHistory
