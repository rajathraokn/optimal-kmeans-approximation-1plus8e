import PhysicalRound
namespace KMeansPhysicalCopies
noncomputable section

/-- Halving both trigger branches adds one bit to the common product scale. -/
theorem random_mixed_branch_scale {X Y : Type*} (L : KMeansSupport.Law X) (R : KMeansSupport.Law Y) (P Q : ℕ)
    (hp : ∀ a ∈ L, ∃ z : ℤ, (z:ℚ) = (P:ℚ)*a.1)
    (hq : ∀ a ∈ R, ∃ z : ℤ, (z:ℚ) = (Q:ℚ)*a.1) :
    ∀ a ∈ mixBranches L R, ∃ z : ℤ, (z:ℚ) = ((2*P*Q:ℕ):ℚ)*a.1 := by
  intro a ha
  rcases List.mem_append.mp ha with left | right
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp left
    obtain ⟨z, hz⟩ := hp w hw
    refine ⟨z*(Q:ℤ), ?_⟩
    push_cast
    rw [hz]
    ring
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp right
    obtain ⟨z, hz⟩ := hq w hw
    refine ⟨z*(P:ℤ), ?_⟩
    push_cast
    rw [hz]
    ring

#print axioms random_mixed_branch_scale
end
end KMeansPhysicalCopies
