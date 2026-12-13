import JointSettlement

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansChordObjective KMeansSignedGrid KMeansStageA KMeansClipHandoff
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
local notation "I" => Id ι κ

theorem coordinate_targets (F : Finset ι) (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (e : I) (he : e ∈ coordinates F S owner) : targets S unit owner e ⊆ S := by
  rcases Finset.mem_union.mp he with group|extra
  · rcases Finset.mem_union.mp group with direct|pair
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp direct
      exact Finset.filter_subset _ _
    · obtain ⟨⟨s,t⟩,hp,rfl⟩ := Finset.mem_map.mp pair
      exact Finset.singleton_subset_iff.mpr (Finset.mem_product.mp hp).1
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp extra
    exact Finset.singleton_subset_iff.mpr hs

end KMeansStarPlan
