import RandomQueries
import PivotCount
import PhysicalSelection
import BudgetedSelection
namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP KMeansBudget
open scoped Classical
noncomputable section

def certifiedCenters [DecidableEq X] (d : X → X → ℚ) (C G : Finset X) (k c : ℕ) (β : ℚ) (T : Finset X) :=
  ∃ α μ rent, dualCheck d C G α μ rent = true ∧ T.Nonempty ∧ T ⊆ G ∧ T.card ≤ k+c ∧
    rationalCost d C T ≤ β*dualValue C G k α μ rent

variable {ε : ℝ} [LinearOrder X] [MetricSpace X]
variable (A : RandomAccuracy ε) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (C F : Finset X) (k : ℕ) (labels : Finset X → Type*) [∀ G,LinearOrder (labels G)] [∀ G,Fintype (labels G)]
variable (build : ∀ G, HardRestriction C F k G →
  RestrictedGrid (labels G) X d C G k (2^A.plan.exponent) A.plan.error)

end
end KMeansPhysicalCopies
