import PhysicalBackup

namespace KMeansHistory
theorem bind_atoms (L : Law σ) (next : σ → Law τ) (P : τ → Prop)
    (h : ∀ a ∈ L.atoms, ∀ b ∈ (next a.2).atoms, P b.2) : ∀ u ∈ (bind L next).atoms, P u.2 := by
  intro u hu
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  exact h a ha v hv

theorem start_atoms (s : σ) (P : σ → Prop) (h : P s) : ∀ u ∈ (start s).atoms, P u.2 := by
  intro u hu
  obtain rfl : u=(1,s) := List.mem_singleton.mp hu
  exact h

theorem run_atoms (s : σ) (step : ℕ → σ → Law σ) (P : σ → Prop) (initial : P s)
    (one : ∀ r u, P u → ∀ v ∈ (step r u).atoms, P v.2) (n : ℕ) :
    ∀ x ∈ (run s step n).atoms, P x.2 := by
  induction n with
  | zero => exact start_atoms s P initial
  | succ r ih => exact bind_atoms _ _ P (fun a ha => one r a.2 (ih a ha))
end KMeansHistory

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped Classical
noncomputable section

end
end KMeansPhysicalCopies
