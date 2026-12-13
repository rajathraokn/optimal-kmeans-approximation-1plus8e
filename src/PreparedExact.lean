import PreparedRestriction
import PhysicalSelection
import MetricInput

namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP
open scoped Classical
noncomputable section

/-- All input-dependent data are fixed before comparison with any optimal set. -/
structure RestrictedGrid (L X : Type*) [LinearOrder X] [PseudoMetricSpace X]
    (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ) (h : ℝ) where
  run : PreparedRun L X Δ
  clients : run.clients=C
  inside : ∀ i, run.site i ∈ G
  start : run.initial.active.card≤k*Δ+3
  lp : Assignment (fun (j:run.clients) (i:G) => d j i) k
  floor : ℝ
  floor_nonneg : 0≤floor
  floor_bound : run.clients.card*floor ≤ h*(dualValue run.clients G k
    (extendZero run.clients lp.α) (extendZero G lp.μ) lp.rent:ℝ)
  grid : ∑ j ∈ run.clients, run.initialCost j ≤
    (1+h)*∑ j ∈ run.clients, max (fraction d run.clients G k lp j:ℝ) floor

variable [LinearOrder X] [PseudoMetricSpace X]
variable (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (C F : Finset X) (k : ℕ)

def HardRestriction (G : Finset X) := G ⊆ F ∧ k<G.card ∧ ¬(C ⊆ G ∧ C.card≤k)

variable (L : Finset X → Type*) [∀ G, LinearOrder (L G)] [∀ G, Fintype (L G)]
variable (S : Schedule Δ h) (γ : ℚ)
variable (prepare : ∀ G, HardRestriction C F k G → RestrictedGrid (L G) X d C G k Δ h)

end
end KMeansPhysicalCopies
