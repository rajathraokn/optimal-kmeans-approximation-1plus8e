import LPGridStart
import SettledBudget

namespace KMeansLP
open KMeansHistory KMeansLinkedGrid KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces
open KMeansChordObjective KMeansSignedGrid KMeansStageA KMeansClipHandoff
open scoped BigOperators
variable {X : Type*} [LinearOrder X]
local notation "I" => Id (KMeansNearestPieces.Label X) X

theorem positive_weights [LinearOrder ι] [LinearOrder κ]
    (F : Finset ι) (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (y : Point ι) (γ : ℚ) (hp : 0≤γ) (mass : ∀ i ∈ F,0≤y i) (sub : ∀ s ∈ S,unit s ⊆ F)
    (e : Id ι κ) (he : e ∈ coordinates F S owner) : 0≤wt unit owner y γ e := by
  rcases Finset.mem_union.mp he with group|extra
  · rcases Finset.mem_union.mp group with direct|pair
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp direct
      exact mass i (Finset.mem_filter.mp hi).1
    · obtain ⟨⟨s,t⟩,hp,rfl⟩ := Finset.mem_map.mp pair
      apply Finset.sum_nonneg
      intro i hi
      exact mass i (sub s (Finset.mem_product.mp hp).1 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp extra
    exact mul_nonneg hp (Finset.sum_nonneg (fun i hi => mass i (sub s hs (Finset.mem_filter.mp hi).1)))

end KMeansLP
