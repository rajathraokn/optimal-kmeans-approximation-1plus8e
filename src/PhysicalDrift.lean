import PhysicalCollision
import PhysicalBounds

/-! The no-forced-touch frozen-clock part of (19) as a theorem about
the concrete rational transition, with all marginal and collision errors
expressed in the round parameters. -/
namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

def frozenChange (A S : Finset (Copy F Δ)) (G : Graph F Δ) (Bth : ℚ)
    (price : F → ℝ) (g m B R : ℝ) (w : Sample F Δ) :=
  let a := 1+m+B*oldMass g S
  let before := physicalCap A (25*R) price
  let after := physicalCap (update A G Bth w) (25*R) price
  let core := shadowNext A S G Bth w price a
  frozenValue g m B after (fun i => price i.1) core-frozenValue g m B before (fun i => price i.1) S

end
end KMeansPhysicalCopies
