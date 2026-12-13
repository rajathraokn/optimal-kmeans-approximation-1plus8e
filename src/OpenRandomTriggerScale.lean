import PhysicalRound
namespace KMeansPhysicalCopies
noncomputable section

/-- Common integer scale for the base and boosted physical trigger probabilities. -/
theorem random_trigger_scale {F : Type*} {Δ : ℕ} (A : Finset (Copy F Δ)) (G : Graph F Δ)
    (p φ : ℚ) (e : Action F Δ) (P H : ℕ) (u v : ℤ)
    (hp : (u:ℚ) = (P:ℚ)*p) (hh : (v:ℚ) = (H:ℚ)*φ) :
    ∃ z : ℤ, (z:ℚ) = ((P*H:ℕ):ℚ)*triggerProb A G p φ e := by
  unfold triggerProb
  split
  · refine ⟨u*((H:ℤ)+v), ?_⟩
    push_cast
    rw [hp,hh]
    ring
  · refine ⟨u*(H:ℤ), ?_⟩
    push_cast
    rw [hp]
    ring

#print axioms random_trigger_scale
end
end KMeansPhysicalCopies
