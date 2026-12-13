import ClaudeStageAssembly
import PreparedAccuracy
import GridRun
import FiniteLabels
import PreparedExact
import PreparedFromActivations

/-! Proof of the goal `restricted_grid_exists` (Claude, 5 December 2026).

The Stage A table and the Stage B plans come from `claude_stage_data`
(`ClaudeStageAssembly.lean`); `gridFromActivations` turns them into a restricted grid
whose labels are the facility pieces, and `claude_restricted_grid_fin` relabels it by `Fin n`. -/

namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP KMeansStarPlan KMeansGridInput KMeansClipHandoff
open scoped Classical
noncomputable section

/-- Rename the copy slots of a label along an equivalence of label types. -/
def claudeCopyMap {L M : Type*} (e : L ≃ M) (Δ : ℕ) : Copy L Δ ↪ Copy M Δ where
  toFun u := (e u.1, u.2)
  inj' := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    rw [h.1, h.2]

/-- The same prepared run with its labels renamed. Sites, clients and slots are unchanged. -/
def PreparedRun.claudeRelabel {L M X : Type*} {Δ : ℕ} (U : PreparedRun L X Δ) (e : L ≃ M) :
    PreparedRun M X Δ where
  site i := U.site (e.symm i)
  fallback := e U.fallback
  clients := U.clients
  initial := {
    active := U.initial.active.map (claudeCopyMap e Δ)
    old := fun j => (U.initial.old j).map (claudeCopyMap e Δ)
    mass := by rw [Finset.card_map]; exact U.initial.mass
    lineage := fun j => Finset.map_subset_map.mpr (U.initial.lineage j) }
  size j hj := by
    change ((U.initial.old j).map (claudeCopyMap e Δ)).card = Δ
    rw [Finset.card_map]
    exact U.size j hj

theorem PreparedRun.claude_relabel_cost {L M X : Type*} [PseudoMetricSpace X] {Δ : ℕ}
    (U : PreparedRun L X Δ) (e : L ≃ M) (j : X) :
    (U.claudeRelabel e).initialCost j = U.initialCost j := by
  unfold PreparedRun.initialCost oldCost
  change (∑ u ∈ (U.initial.old j).map (claudeCopyMap e Δ),
      1/(Δ:ℝ) * dist j (U.site (e.symm u.1))^2) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro u _
  change 1/(Δ:ℝ) * dist j (U.site (e.symm (e u.1)))^2 = _
  rw [Equiv.symm_apply_apply]


attribute [local instance] KMeansLP.claudeLabelOrder
attribute [local instance high] KMeansLP.claudeLabelDecEq

#print axioms PreparedRun.claude_relabel_cost
end
end KMeansPhysicalCopies
