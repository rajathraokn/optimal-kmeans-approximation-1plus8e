import OpenRestrictedGrid
import LPDuality
import ActiveGrid
import EncodedSearchSize

namespace KMeansHistory
open KMeansPhysicalCopies KMeansLP
open scoped Classical
noncomputable section

/-- A single family of bounded-size grids, fixed for the input before comparing
with any competitor. Non-hard restrictions may use the empty label type. -/
structure MetricInput.BudgetedGrids (I : MetricInput) (E : FixedAccuracy ε) where
  count : Finset (Fin I.n) → ℕ
  bound : ∀ G, count G ≤ I.k * 2^E.exponent + 4
  build : I.GridBuilder E (fun G => Fin (count G))

theorem MetricInput.budgetedGrids_exist (I : MetricInput) (E : FixedAccuracy ε) :
    Nonempty (I.BudgetedGrids E) := by
  letI : MetricSpace (Fin I.n) := I.space
  have one (G) (hg : HardRestriction I.clients I.facilities I.k G) :
      ∃ n ≤ I.k * 2^E.exponent + 4,
        Nonempty (RestrictedGrid (Fin n) (Fin I.n) I.d I.clients G I.k (2^E.exponent) E.error) := by
    obtain ⟨_, big, hard⟩ := hg
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (lt_trans I.positive big)
    obtain ⟨W⟩ := assignment_exists_rat (fun (j : I.clients) (i : G) => I.d j i) I.k I.positive (⟨f,hf⟩ : G)
    obtain ⟨n, ⟨R⟩⟩ := restricted_grid_exists ε E I.d (fun _ _ => rfl) I.clients G I.k hard big I.positive W
    exact ⟨Fintype.card R.run.usedLabels, by simpa only [Fintype.card_coe] using R.usedLabels_card,
      ⟨R.onUsedLabels.claudeRelabel (Fintype.equivFin R.run.usedLabels)⟩⟩
  let count (G) := if hg : HardRestriction I.clients I.facilities I.k G then (one G hg).choose else 0
  refine ⟨⟨count, ?_, ?_⟩⟩
  · intro G
    by_cases hg : HardRestriction I.clients I.facilities I.k G
    · simpa only [count, dif_pos hg] using (one G hg).choose_spec.1
    · simp [count, hg]
  · intro G hg
    change RestrictedGrid (Fin (count G)) _ _ _ _ _ _ _
    rw [show count G = (one G hg).choose from dif_pos hg]
    exact (one G hg).choose_spec.2.some

def MetricInput.budgetedGrids (I : MetricInput) (E : FixedAccuracy ε) : I.BudgetedGrids E :=
  (I.budgetedGrids_exist E).some

/-- Total binary function induced by the exact-budget selection with those grids. -/
def budgetedSelection (E : FixedAccuracy ε) : List Bool → List Bool :=
  runOnBits fun I => I.preparedMask E (fun G => Fin ((I.budgetedGrids E).count G)) (I.budgetedGrids E).build

theorem budgetedSelection_bound (E : FixedAccuracy ε) (he : 0 < ε) (boxes : KMeansKernel.remaining)
    (I : MetricInput) :
    let out := budgetedSelection E I.encode
    let S := readMask I.n out
    out.length = I.n ∧ S ⊆ I.facilities ∧ S.card = I.k ∧
      ∀ O ⊆ I.facilities, O.card = I.k → (rationalCost I.d I.clients S : ℝ) ≤
        (1+8/Real.exp 1+ε) * (rationalCost I.d I.clients O : ℝ) :=
  binary_prepared_bound ε he E (fun I G => Fin ((I.budgetedGrids E).count G))
    (fun I => (I.budgetedGrids E).build) boxes I

/-- Bound the histories of each hard restriction in this same binary selector.
The bound is polynomial in the encoded input length for each fixed accuracy. -/
theorem budgetedSelection_histories (E : FixedAccuracy ε) (I : MetricInput) (G : Finset (Fin I.n))
    (hg : HardRestriction I.clients I.facilities I.k G) :
    letI : MetricSpace (Fin I.n) := I.space
    let U := ((I.budgetedGrids E).build G hg).run
    let P := U.physicalPlan I.d (fun _ _ => rfl) E.schedule (E.schedule.threshold E.error)
    let Δ := 2^E.exponent
    P.finalLaw.atoms.length ≤ 8^E.schedule.rounds *
      ((I.encode.length * Δ + 4) * Δ + 1)^(12 * E.schedule.rounds) := by
  letI : MetricSpace (Fin I.n) := I.space
  let U := ((I.budgetedGrids E).build G hg).run
  apply (physical_history_size U.initial (U.geometry I.d (fun _ _ => rfl)) E.schedule.clock
    (fun _ u graph => heavyThreshold (E.schedule.threshold E.error) u.active graph) E.schedule.rounds).trans
  simp only [Fintype.card_fin]
  have hk : I.k ≤ I.encode.length := I.capacity.trans
    ((show I.facilities.card ≤ I.n by simpa using Finset.card_le_univ I.facilities).trans I.dimension_length)
  have size := (I.budgetedGrids E).bound G
  gcongr
  exact size.trans (by gcongr)

#print axioms MetricInput.budgetedGrids_exist
#print axioms budgetedSelection_bound
#print axioms budgetedSelection_histories
end
end KMeansHistory
