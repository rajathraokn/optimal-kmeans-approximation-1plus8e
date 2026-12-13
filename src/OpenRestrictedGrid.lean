import ClaudeRestrictedGridLemmas
import PreparedAccuracy
import GridFromStages
import LPRawCosts
import PenaltyCosts
import SettledBudget
import CountStatistics
namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP
open scoped Classical
noncomputable section

/-- Produce a finite labeled grid on every hard restriction from the raw
metric and LP assignment. The label universe may depend on the input. -/
theorem restricted_grid_exists {X : Type} [LinearOrder X] [MetricSpace X]
    (ε : ℝ) (E : FixedAccuracy ε) (d : X → X → ℚ)
    (metric : ∀ i j, (d i j:ℝ)=dist i j) (C G : Finset X) (k : ℕ)
    (hard : ¬(C ⊆ G ∧ C.card≤k)) (big : k<G.card) (kp : 0<k)
    (W : Assignment (fun (j:C) (i:G) => d j i) k) :
    ∃ n : ℕ, Nonempty (RestrictedGrid (Fin n) X d C G k (2^E.exponent) E.error) :=
  by
    exact claude_restricted_grid_exists ε E d metric C G k hard big kp W
#print axioms restricted_grid_exists
end
end KMeansPhysicalCopies
