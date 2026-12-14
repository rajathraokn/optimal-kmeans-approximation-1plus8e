import KernelDomain
import RationalBox

/-! A rational, executable test of the four homogeneous tangent inequalities.
The numerical choice of the two tangent points is outside the trusted proof. -/
namespace KMeansBox
open KMeansKernel KMeansClock KMeansFrozen
namespace Box

instance : Add Box := ⟨add⟩
instance : Sub Box := ⟨sub⟩
instance : Mul Box := ⟨mul⟩
instance (n : ℕ) : OfNat Box n := ⟨point n⟩

end Box

end KMeansBox
