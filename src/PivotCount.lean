import PivotHorizon
import CountHistories
import PreparedRestriction

namespace KMeansPhysicalCopies
open KMeansHistory KMeansCountLaw KMeansSupport
open private KMeansPhysicalCopies.selectedActions from PivotPhysical
/-- Evaluate the adaptive threshold by counting outgoing edges in the realized graph. -/
def pivotThreshold {F : Type*} {Δ : ℕ} [DecidableEq (Copy F Δ × Copy F Δ)] (b : ℚ)
    (A : Finset (Copy F Δ)) (G : Graph F Δ) : ℚ :=
  max 1 (b * ∑ h ∈ A, max (1 - ((A.filter (fun i => (i,h) ∈ G)).card : ℚ) / Δ) 0)

theorem pivotThreshold_eq {F : Type*} {Δ : ℕ} [DecidableEq (Copy F Δ × Copy F Δ)] (b : ℚ)
    (A : Finset (Copy F Δ)) (G : Graph F Δ) : pivotThreshold b A G = heavyThreshold b A G := by
  unfold pivotThreshold heavyThreshold imbalance outMass
  congr 2
  apply Finset.sum_congr rfl
  intro h _
  have eq : A.filter (fun i => (i,h) ∈ G) = outgoing A G h := by ext i; simp [outgoing]
  rw [eq]

open scoped Classical
noncomputable section
variable {F C : Type*} {Δ : ℕ} [DecidableEq F] [LinearOrder (Copy F Δ)]

/-- On every admissible draw, all state fields of the executable update agree
with the update used to analyze the physical process. -/
theorem applyDraw_eq_advance (S : State F C Δ) (G : Graph F Δ) (good : admissible S.active G)
    (B : ℚ) (w : Sample F Δ) : applyDraw S B (G,w) = advance S G good B w := by
  have cap := (transition_valid S.active ∅ G B w S.mass (Finset.empty_subset _) good).1
  unfold update at cap
  simp only [applyDraw,effects_eq,refill_eq,keep_eq,dif_pos cap,advance,update,remain]

variable [LinearOrder (Copy F Δ × Copy F Δ)] [LinearOrder (Action F Δ)]

variable [Fintype F]

#print axioms pivotThreshold_eq
#print axioms applyDraw_eq_advance
end
end KMeansPhysicalCopies
