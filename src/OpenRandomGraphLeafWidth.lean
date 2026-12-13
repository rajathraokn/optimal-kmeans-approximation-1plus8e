import PivotGraph
import OpenRandomTargetWidth
namespace KMeansPivot
open KMeansSupport
noncomputable section

/-- Tagging the targets of an edge law preserves its common denominator. -/
theorem random_graph_leaf_width [LinearOrder J] (i : I) (F : Finset J) (k b : ℕ) (q : I → J → ℚ)
    (bits : ∀ h ∈ F, (q i h).den ≤ 2^b) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(F.card*b) ∧
      ∀ a ∈ (rowBlock F (fun j => target F k (q j)) i).2, ∃ z : ℤ, (z:ℚ) = (D:ℚ)*a.1 :=
  by
    obtain ⟨D,pos,size,entries⟩ := random_target_width F k b (q i) bits
    refine ⟨D,pos,size,?_⟩
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    rcases entries v hv with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simpa using hz
#print axioms random_graph_leaf_width
end
end KMeansPivot
