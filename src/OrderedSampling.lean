import PivotSampling

namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding

/-- Order the physical slots and event coordinates lexicographically by input label. -/
def lexOrder (α β : Type*) [LinearOrder α] [LinearOrder β] : LinearOrder (α × β) :=
  LinearOrder.lift' (fun x : α × β => toLex x) (fun _ _ h => congrArg ofLex h)

/-- Tie-breaking data for the physical sampler. This separate class keeps the
label comparison local to computation and leaves all analysis predicates intact. -/
class SamplingOrder (F : Type*) where
  order : LinearOrder F

instance {F : Type*} [o : LinearOrder F] : SamplingOrder F := ⟨o⟩

/-- Abstract existence arguments on an unordered label type may still use the
process. On ordered input labels the higher-priority instance above is used. -/
noncomputable instance (priority := 10) {F : Type*} : SamplingOrder F := by
  classical
  exact ⟨linearOrderOfSTO WellOrderingRel⟩

section
variable {F : Type*} [SamplingOrder F] {Δ : ℕ}
local instance : LinearOrder F := SamplingOrder.order
local instance : LinearOrder (Copy F Δ) := lexOrder F (Fin Δ)
local instance : LinearOrder (Copy F Δ × Copy F Δ) := lexOrder _ _
local instance : LinearOrder (Option (Copy F Δ)) := inferInstanceAs (LinearOrder (WithBot (Copy F Δ)))
local instance : LinearOrder (Action F Δ) := lexOrder _ _

def orderedNode (A : Finset (Copy F Δ)) (geom : Geometry F) (τ : ℚ) (i : Copy F Δ) :=
  clippedNode A geom τ i

def orderedGraph (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ) (mass : Δ ≤ A.card) :=
  pivotGraph A geom clock mass

def orderedBranches (A : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ) :=
  pivotBranches A G clock.B clock.p clock.φ clock.nonnegative clock.boost.1 clock.legal

theorem orderedNode_spec (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ)
    (mass : Δ ≤ A.card) (i : Copy F Δ) :
    let N := (orderedNode A geom clock.τ i).1
    let q := (orderedNode A geom clock.τ i).2
    0 ≤ N ∧ (∑ h ∈ A, q h)=Δ ∧ (∀ h ∈ own A i, q h=1) ∧
    ∀ h ∈ A, (0 ≤ q h ∧ q h ≤ 1) ∧
      (q h<1 → N*(1-clock.τ*q h) ≤ geom.d i.1 h.1) ∧
      (0<q h → geom.d i.1 h.1 ≤ N*(1-clock.τ*q h)) :=
  pivotNode_spec A geom clock mass i

theorem orderedGraph_spec (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ)
    (mass : Δ ≤ A.card) :
    let M := (orderedGraph A geom clock mass).val
    let q := fun i => (orderedNode A geom clock.τ i).2
    IsLaw M ∧ M.length ≤ (1+A.card*A.card)^2+1 ∧
      (∀ a ∈ M, a.2 ⊆ A ×ˢ A ∧ admissible A a.2 ∧ ∀ i ∈ A, ∀ h ∈ inbound A a.2 i, 0 < q i h) ∧
      (∀ i ∈ A, ∀ h ∈ A, mean M (hit {(i,h)}) = q i h) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ h ∈ A, ∀ g ∈ A, mean M (hit {(i,h),(j,g)}) = q i h*q j g :=
  pivotGraph_spec A geom clock mass

end
end KMeansPhysicalCopies
