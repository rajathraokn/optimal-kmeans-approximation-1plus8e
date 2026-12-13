import PreparedRadius
import InitialSlots

namespace KMeansPhysicalCopies
open KMeansInitialSlots
open scoped Classical
noncomputable section

variable [LinearOrder F]

/-- Interpret the Stage B slot table directly in the physical copy process. -/
def runOfSlots (labels : Finset F) (site : F → X) (fallback : F) (C : Finset X)
    (ne : C.Nonempty) (d : X → X → ℚ) (n : F → ℕ) (Δ : ℕ)
    (size : ∀ j ∈ C, (witness labels n Δ (fun i => (d j (site i))^2)).card=Δ) :
    PreparedRun F X Δ where
  site := site
  fallback := fallback
  clients := C
  initial := {
    active := active labels n Δ
    old := fun j => witness labels n Δ (fun i => (d j (site i))^2)
    lineage := fun _ => Finset.filter_subset _ _
    mass := by
      obtain ⟨j,hj⟩ := ne
      apply (size j hj).ge.trans
      apply Finset.card_le_card
      exact Finset.filter_subset _ _
  }
  size := size

variable [PseudoMetricSpace X]

theorem runOfSlots_bill (labels : Finset F) (site : F → X) (fallback : F) (C : Finset X)
    (ne : C.Nonempty) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
    (n : F → ℕ) (Δ : ℕ)
    (size : ∀ j ∈ C, (witness labels n Δ (fun i => (d j (site i))^2)).card=Δ) :
    let U := runOfSlots labels site fallback C ne d n Δ size
    ∑ j ∈ C, U.initialCost j =
      ((∑ j ∈ C, (1/(Δ:ℚ))*(∑ u ∈ witness labels n Δ (fun i => (d j (site i))^2), (d j (site u.1))^2):ℚ):ℝ) := by
  dsimp only
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  unfold PreparedRun.initialCost oldCost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [metric]
  rfl

#print axioms runOfSlots_bill
end
end KMeansPhysicalCopies
