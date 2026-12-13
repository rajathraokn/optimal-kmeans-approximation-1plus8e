import PivotGraph
import PivotTransition
import PhysicalHistories

namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding
open private KMeansPhysicalCopies.at_start from PhysicalHistories
variable {F : Type*} {Δ : ℕ} [DecidableEq F] [LinearOrder (Copy F Δ)]

variable [LinearOrder (Copy F Δ × Copy F Δ)] [LinearOrder (Action F Δ)]

private def selectedActions (A : Finset (Copy F Δ)) (G : Graph F Δ) (c : Clock Δ) :
    KMeansHistory.Law (Sample F Δ) :=
  let z := pivotBranches A G c.B c.p c.φ c.nonnegative c.boost.1 c.legal
  asHistory (mixBranches z.val.1 z.val.2) (mix_valid _ _ z.property.1 z.property.2.1)

end KMeansPhysicalCopies
