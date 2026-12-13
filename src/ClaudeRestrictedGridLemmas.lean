import ClaudeStageAssembly
import PreparedAccuracy
import GridFromStages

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

/-- A restricted grid stays a restricted grid after renaming its labels. -/
def RestrictedGrid.claudeRelabel {L M X : Type*} [LinearOrder X] [PseudoMetricSpace X]
    {d : X → X → ℚ} {C G : Finset X} {k Δ : ℕ} {h : ℝ}
    (R : RestrictedGrid L X d C G k Δ h) (e : L ≃ M) : RestrictedGrid M X d C G k Δ h where
  run := R.run.claudeRelabel e
  clients := R.clients
  inside i := R.inside (e.symm i)
  start := by
    change (R.run.initial.active.map (claudeCopyMap e Δ)).card ≤ k*Δ+3
    rw [Finset.card_map]
    exact R.start
  lp := R.lp
  floor := R.floor
  floor_nonneg := R.floor_nonneg
  floor_bound := R.floor_bound
  grid := by
    have cost := PreparedRun.claude_relabel_cost R.run e
    change ∑ j ∈ R.run.clients, (R.run.claudeRelabel e).initialCost j ≤ _
    simp only [cost]
    exact R.grid

/-- A restricted grid over any finite label type gives one over `Fin n`. -/
theorem claude_restricted_grid_fin {L X : Type*} [Fintype L] [LinearOrder X] [PseudoMetricSpace X]
    {d : X → X → ℚ} {C G : Finset X} {k Δ : ℕ} {h : ℝ} (R : RestrictedGrid L X d C G k Δ h) :
    ∃ n : ℕ, Nonempty (RestrictedGrid (Fin n) X d C G k Δ h) :=
  ⟨Fintype.card L, ⟨R.claudeRelabel (Fintype.equivFin L)⟩⟩

/-- The statement of the open goal `restricted_grid_exists`, reduced to producing a
restricted grid over some finite label type (for example the output of
`gridFromActivations`, whose label type is a `Finset`). -/
theorem claude_restricted_grid_of_finite {X : Type} [LinearOrder X] [MetricSpace X]
    (ε : ℝ) (E : FixedAccuracy ε) (d : X → X → ℚ) (C G : Finset X) (k : ℕ)
    (grid : ∃ (L : Type) (_ : Fintype L), Nonempty (RestrictedGrid L X d C G k (2^E.exponent) E.error)) :
    ∃ n : ℕ, Nonempty (RestrictedGrid (Fin n) X d C G k (2^E.exponent) E.error) := by
  obtain ⟨L, _, ⟨R⟩⟩ := grid
  exact claude_restricted_grid_fin R


attribute [local instance] KMeansLP.claudeLabelOrder
attribute [local instance high] KMeansLP.claudeLabelDecEq

/-- The statement of `restricted_grid_exists` (goal `restricted_grid.goal`). -/
theorem claude_restricted_grid_exists {X : Type} [LinearOrder X] [MetricSpace X]
    (ε : ℝ) (E : FixedAccuracy ε) (d : X → X → ℚ)
    (metric : ∀ i j, (d i j:ℝ)=dist i j) (C G : Finset X) (k : ℕ)
    (hard : ¬(C ⊆ G ∧ C.card≤k)) (big : k<G.card) (kp : 0<k)
    (W : Assignment (fun (j:C) (i:G) => d j i) k) :
    ∃ n : ℕ, Nonempty (RestrictedGrid (Fin n) X d C G k (2^E.exponent) E.error) := by
  have _ := big
  have _ := kp
  have diag : ∀ i, d i i = 0 := fun i => by
    have h : (d i i : ℝ) = 0 := by rw [metric, dist_self]
    exact_mod_cast h
  have sym : ∀ i j, d i j = d j i := fun i j => by
    have h : (d i j : ℝ) = d j i := by rw [metric, metric, dist_comm]
    exact_mod_cast h
  have nn : ∀ i j, 0 ≤ d i j := fun i j => by
    have h : (0:ℝ) ≤ d i j := by rw [metric]; exact dist_nonneg
    exact_mod_cast h
  have tri : ∀ i j k, d i j ≤ d i k + d j k := fun i j k => by
    have h : (d i j : ℝ) ≤ d i k + d j k := by
      rw [metric, metric, metric, dist_comm j k]
      exact dist_triangle i k j
    exact_mod_cast h
  have separated : ∀ i j, d i j = 0 → i = j := fun i j h0 => by
    have h : dist i j = 0 := by rw [← metric]; exact_mod_cast h0
    exact dist_eq_zero.mp h
  have dp : 0 < 2^E.exponent := by positivity
  have hp : 0 < E.error := E.positive
  have h1 : E.error < 1 := by exact_mod_cast E.small
  obtain ⟨n, p, bound, raw, pen, weights, sup, budget⟩ := claude_stage_data d C G k (2^E.exponent) dp
    E.even_grid W E.error hp h1 E.grid separated hard diag sym nn tri
  have cn := hard_nonempty C G k hard
  obtain ⟨opened, one, _⟩ := opening_data d C G k W cn
  have fl := floor_init d C G k W E.error hp separated hard
  have dpos : 0 < E.grid.δ := E.grid.delta.1
  have pm : 0 < E.grid.M := lt_of_lt_of_le (div_pos (by norm_num) E.grid.delta.1) E.grid.length.1
  obtain ⟨geo, _, total, positive, _, reps, _, _⟩ := construct_with_geometry C G d (extendZero G W.opening)
    (lpFloor d C G k W E.error) E.grid.M E.grid.δ E.grid.γ (fun i hi => (opened i hi).1) one fl.1.le diag sym nn
    tri dpos (by linarith [E.grid.delta.2]) pm
  have pieceF := claude_piece_facts C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ
    opened one
  have small : ∀ s ∈ (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).reps,
      (1+E.grid.γ)*deficit (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).unit
        (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).owner
        (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) s ≤ 1/4 := by
    intro s hs
    exact (mul_le_mul_of_nonneg_left (reps s hs).2.2.2 (by linarith [E.grid.boost.1])).trans E.grid.deficit
  have mpos : ∀ s ∈ (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).reps,
      0 < KMeansClipHandoff.mass
        (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).facilities
        (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).owner
        (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) s := by
    intro s hs
    have e : KMeansClipHandoff.mass
        (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).facilities
        (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).owner
        (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) s =
        1 - deficit (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).unit
          (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).owner
          (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) s := by
      unfold KMeansClipHandoff.mass
      rw [(reps s hs).1, (reps s hs).2.1]
      ring
    rw [e]
    have := (small s hs)
    have := (reps s hs).2.2.1
    have := E.grid.boost.1
    nlinarith
  have fne : (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).facilities.Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty] at empty
    rw [empty, Finset.sum_empty] at total
    linarith
  obtain ⟨p0, hp0⟩ := fne
  exact claude_restricted_grid_fin (gridFromActivations C G
    (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).facilities
    (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).reps
    Prod.fst ⟨p0, hp0⟩ (fun i hi => (pieceF i hi).1) cn d metric
    (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).owner
    (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) (2^E.exponent) k dp E.even_grid
    (fun i => n.opening (KMeansStarPlan.Id.direct i))
    (incomingCount (coordinates
      (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).facilities
      (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).reps
      (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).owner) n.activation)
    (deficit (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).unit
      (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).owner
      (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2))
    E.grid.γ p W E.error (lpFloor d C G k W E.error) fl.1.le fl.2 (fun i _ => geo.maps i)
    (fun i hi => (positive i hi).le) mpos bound raw small pen weights sup budget)

#print axioms PreparedRun.claude_relabel_cost
#print axioms claude_restricted_grid_fin
#print axioms claude_restricted_grid_exists
end
end KMeansPhysicalCopies
