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

/-- At every reached history the original neighborhood either remains physically
and analytically intact, or an already integral site gives a 5R backup. -/
theorem protected_history [SamplingOrder F] [PseudoMetricSpace X] (geom : Geometry F) (site : F → X)
    (metric : ∀ i j, (geom.d i j:ℝ) = dist (site i) (site j)) (clock : ℕ → Clock Δ)
    (threshold : ℕ → State F J Δ → Graph F Δ → ℚ) (initial : State F J Δ)
    (price : J → F → ℝ) (coef : ℕ → J → Finset (Copy F Δ) → ℝ)
    (j : J) (client : X) (R : ℝ) (size : (initial.old j).card=Δ)
    (near : ∀ t ∈ initial.old j, dist client (site t.1) ≤ R) (n : ℕ) :
    let N := initial.old j
    let step := fun r => trackedStep geom (clock r) (threshold r) price (coef r)
    ∀ u ∈ (run (initialTracked initial) step n).atoms,
      u.2.phys.old j ⊆ N ∧ hasBackup N j client site R u.2 := by
  let P := fun u : Tracked F J Δ =>
    u.phys.old j ⊆ initial.old j ∧ hasBackup (initial.old j) j client site R u
  refine run_atoms (initialTracked initial) _ P ⟨Finset.Subset.rfl,Or.inl ⟨rfl,rfl⟩⟩ ?_ n
  intro r T h
  refine bind_atoms _ _ P ?_
  intro a ha
  have ok := (graphOK T.phys geom (clock r)).2 a ha
  rw [trackBranch,dite_eq_left ok]
  refine bind_atoms _ _ P ?_
  intro x _
  refine start_atoms _ P ?_
  refine ⟨?_,backup_round geom site metric (clock r) T a ha _ x.2 price (coef r)
    _ size j client R near h.2⟩
  intro i hi
  exact h.1 (((mem_old ..).mp hi).1.1)

#print axioms protected_history
end
end KMeansPhysicalCopies
