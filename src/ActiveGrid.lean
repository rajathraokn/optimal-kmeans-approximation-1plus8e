import PreparedExact
import FiniteLabels
import PhysicalSearchSize

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped Classical
noncomputable section

/-- Labels used initially, together with the designated fallback site. -/
def PreparedRun.usedLabels (U : PreparedRun F X Δ) : Finset F :=
  insert U.fallback (U.initial.active.image Prod.fst)

theorem PreparedRun.usedLabels_card (U : PreparedRun F X Δ) :
    U.usedLabels.card ≤ U.initial.active.card + 1 := by
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

variable [LinearOrder X] [PseudoMetricSpace X] {d : X → X → ℚ} {C G : Finset X} {k Δ : ℕ} {h : ℝ}

/-- Discard unused labels before forming any physical histories. The same LP pair,
client lineages, initial cost and fallback facility work on the smaller label set. -/
def RestrictedGrid.onUsedLabels (R : RestrictedGrid F X d C G k Δ h) :
    RestrictedGrid R.run.usedLabels X d C G k Δ h := by
  let A := R.run.usedLabels
  let fallback : A := ⟨R.run.fallback, Finset.mem_insert_self _ _⟩
  have within : ∀ u ∈ R.run.initial.active, u.1 ∈ A :=
    fun u hu => Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hu)
  let U := R.run.finiteLabels A fallback within
  refine ⟨U, R.clients, fun i => R.inside i.val, ?_, R.lp, R.floor,
    R.floor_nonneg, R.floor_bound, ?_⟩
  · exact (restrict_card A R.run.initial.active within).le.trans R.start
  · change (∑ j ∈ R.run.clients, (R.run.finiteLabels A fallback within).initialCost j) ≤ _
    simp only [PreparedRun.finite_cost]
    exact R.grid

theorem RestrictedGrid.usedLabels_card (R : RestrictedGrid F X d C G k Δ h) :
    R.run.usedLabels.card ≤ k * Δ + 4 :=
  R.run.usedLabels_card.trans (Nat.add_le_add_right R.start 1)

/-- The physical histories of this restricted grid are bounded by the opening budget
alone, even if the original grid had an arbitrarily large label universe. -/
theorem RestrictedGrid.used_history_bound [LinearOrder F] (R : RestrictedGrid F X d C G k Δ h)
    (metric : ∀ i j, (d i j : ℝ) = dist i j) (S : Schedule Δ h) (γ : ℚ) :
    let U := R.onUsedLabels.run
    let P := U.physicalPlan d metric S (S.threshold γ)
    P.finalLaw.atoms.length ≤ 8^S.rounds * ((k * Δ + 4) * Δ + 1)^(12 * S.rounds) := by
  let U := R.onUsedLabels.run
  apply (physical_history_size U.initial (U.geometry d metric) S.clock
    (fun _ u graph => heavyThreshold (S.threshold γ) u.active graph) S.rounds).trans
  simp only [Fintype.card_coe]
  gcongr
  exact R.usedLabels_card

#print axioms RestrictedGrid.onUsedLabels
#print axioms RestrictedGrid.usedLabels_card
#print axioms RestrictedGrid.used_history_bound

end
end KMeansPhysicalCopies
