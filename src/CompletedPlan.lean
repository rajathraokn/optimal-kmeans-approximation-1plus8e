import BackupHistories

namespace KMeansPhysicalCopies
open KMeansHistory KMeansCountLaw
open scoped Classical
noncomputable section

def completedPlan [LinearOrder F] [LinearOrder J] [DecidableEq X] (geom : Geometry F) (site : F → X)
    (clock : ℕ → Clock Δ) (b : ℚ) (T : ℕ) (s : State F J Δ)
    (C : Finset J) (R : J → ℚ) (fallback : F) (price : J → F → ℝ)
    (coef : ℕ → J → Finset (Copy F Δ) → ℝ) : Plan X (Tracked F J Δ) where
  startState := initialTracked s
  step := fun r => trackedStep geom (clock r) (fun u G => heavyThreshold b u.active G) price (coef r)
  rounds := T
  centers := fun u => (physicalCenters C s.old R fallback u.phys).image site

/-- This terminal predicate and the one-step escape bound use one common law.
Each label maps to its candidate in the current facility restriction. -/
theorem plan_terminal [LinearOrder F] [LinearOrder J] [DecidableEq X] [PseudoMetricSpace X]
    (geom : Geometry F) (site : F → X) (clock : ℕ → Clock Δ) (b : ℚ) (T : ℕ)
    (s : State F J Δ) (C : Finset J) (R : J → ℚ) (fallback : F) (price : J → F → ℝ)
    (coef : ℕ → J → Finset (Copy F Δ) → ℝ) (G : Finset X) (k : ℕ)
    (inside : ∀ f, site f ∈ G) (start : s.active.card≤k*Δ+3)
    (client : J → X) (dp : 0<Δ) (size : ∀ j ∈ C, (s.old j).card=Δ)
    (near : ∀ j ∈ C, ∀ h ∈ s.old j, dist (client j) (site h.1)≤(R j:ℝ))
    (u : Tracked F J Δ)
    (good : badAt (fun v : Tracked F J Δ => v.phys.active.card) s.active.card (copyAllowance Δ b) T u = false) :
    (completedPlan geom site clock b T s C R fallback price coef).eligible G k
      (3+T*copyAllowance Δ b) u = true := by
  obtain ⟨ne,_,_,packed,_⟩ := physicalCenters_spec C s.old R fallback u.phys dp size site client near
  have finish : u.phys.active.card≤s.active.card+T*copyAllowance Δ b := by simpa [badAt] using good
  apply decide_eq_true
  refine ⟨ne.image _,?_,Finset.card_image_le.trans (count_terminal _ _ _ _ _ _ _ dp start finish packed)⟩
  intro f hf
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
  exact inside j

#print axioms plan_terminal
end
end KMeansPhysicalCopies
