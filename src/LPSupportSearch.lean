import LPFeasibilityBox
import PivotCompression
namespace KMeansLP
open KMeansPivot
open scoped BigOperators

def SupportFeasible {R C : Type*} (ids : List R) (A : R → C → ℚ) (b : R → ℚ) (S : Finset C) : Prop :=
  ∃ w : C → ℚ, (∀ j ∈ S, 0 ≤ w j) ∧ ∀ i ∈ ids, moment S (A i) w = b i

end KMeansLP
