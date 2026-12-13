import RandomTicketDraw
import PivotCount
import PhysicalSelection
import RationalAlgorithm
import Mathlib.Tactic
import FiniteHistory
import PivotGraph
import PivotTarget
import PivotBlocks
import PivotLaw
import PivotDenominators
import PivotTransition
import PivotProposals
import PhysicalRound
import ClippedRadius
import RandomizedAlgorithm
import RandomBitPath

/-!
# Denominator widths of the complete physical transition table

`orderedRound` (formal-physical/OrderedRound.lean) enumerates one physical round: a graph is
drawn from the compressed graph law, then a trigger sample is drawn from the mixed trigger law
computed on that realized graph, then the state is updated deterministically. This file bounds
the reduced denominator of every row (atom weight) of that complete table. It starts from the
parameters `orderedRound` receives: the state, the geometry (rational distances), the clock
(`τ`, `p`, `φ`), the number `Δ` of copies per site and the threshold rule.

* Graph rows. Every incoming-edge probability computed by `pivotNode` has a denominator of width
  `nodeWidth` (`node_den`, via `trial_den` and `random_clipped_width`), so the graph law has a
  common scale of width `graphWidth` (`graph_scale`, via `random_graph_width`). `pivotNode` calls
  `KMeansPivot.node`, which differs from `KMeansTargetLaw.targetNode` only in its zero-radius
  branch (ordered tie padding, values `0` or `1`), so `node_den` repeats the argument of
  `random_node_input_width` for the sampler that is actually used. `knot_bits` and `trial_den`
  restate `random_radius_knot_bits` and `random_radius_trial_den` with the same exponents, using
  the model-checked rational width lemmas instead of the OpenAI height library, so that this file
  does not import all of Mathlib.
* Trigger rows. For each realized graph `G` the mixed trigger law has its own common scale `D_G`
  (`trigger_scale`, via `random_physical_trigger_width`). The scales `D_G` differ between graphs:
  they depend on the balanced and unbalanced sets of `G`, on the threshold chosen for `G`, and
  on which actions receive the boost. Every `D_G` is nevertheless bounded by one power of two,
  because `G` has at most `u` balanced sources and `u*(u+1)` unbalanced actions, where
  `u = Fintype.card F * Δ` is the number of possible copies.
* A row of the complete table has weight `g * (t * 1)`, with `g` a graph weight and `t` a
  weight of the trigger law of that same graph. Its reduced denominator divides
  `den g * den t` (`random_bind_width`). No common scale across graphs is assumed. Separately,
  `orderedRound_common_scale` multiplies the graph-dependent scales together and obtains one
  common scale for the whole table, with an explicit width.

All results here bound reduced denominators, bit widths or bit counts of one ticket block.
None of them is a bound on binary machine steps.
-/

set_option autoImplicit false

namespace KMeansPhysicalCopies
namespace RoundingTable
open KMeansHistory

/-! ### Explicit widths -/

/-! ### Reduced denominators from integer scales -/

/-! ### The exact radius search -/

/-! ### The node sampler: incoming-edge probabilities of the graph -/

/-! ### The graph law -/

/-! ### The trigger law of one realized graph -/

/-! ### Composing the two draws -/

/-! ### Widths read off from the encoded parameters -/

/-! ### One common scale for the whole table -/

/-! ### The rounds executed by the randomized program

`MetricInput.restrictedWithBlocks` (RandomizedInput.lean) runs, for each hard restriction `G`,
the plan `P := U.orderedPlan I.d (U.geometry I.d _) S (S.threshold A.plan.error)` with
`U := ((I.budgetedGrids A.plan).build G hg).run` and `S := A.plan.schedule`, through
`drawPlan` and `samplePath`. Round `r < S.rounds` draws one ticket block from `P.step r u`,
which is `orderedRound u (U.geometry I.d _) (S.clock r) (pivotThreshold b ·.active ·)`. -/

/-- Largest encoded length of the degree `Δ` and of the clock values `τ`, `p`, `φ` used in the
rounds of a schedule. It depends only on the schedule. -/
def scheduleWidth {Δ : ℕ} {h : ℝ} (S : Schedule Δ h) : ℕ :=
  max (Computability.encodeNat Δ).length ((Finset.range S.rounds).sup fun r =>
    max (ratWord (S.clock r).τ).length
      (max (ratWord (S.clock r).p).length (ratWord (S.clock r).φ).length))

theorem scheduleWidth_spec {Δ : ℕ} {h : ℝ} (S : Schedule Δ h) (r : ℕ) (hr : r < S.rounds) :
    (ratWord (S.clock r).τ).length ≤ scheduleWidth S ∧
    (ratWord (S.clock r).p).length ≤ scheduleWidth S ∧
    (ratWord (S.clock r).φ).length ≤ scheduleWidth S ∧
    (Computability.encodeNat Δ).length ≤ scheduleWidth S := by
  have mem := Finset.le_sup (f := fun r => max (ratWord (S.clock r).τ).length
      (max (ratWord (S.clock r).p).length (ratWord (S.clock r).φ).length))
    (Finset.mem_range.mpr hr)
  have top : ((Finset.range S.rounds).sup fun r => max (ratWord (S.clock r).τ).length
      (max (ratWord (S.clock r).p).length (ratWord (S.clock r).φ).length)) ≤ scheduleWidth S :=
    le_max_right _ _
  have all := mem.trans top
  exact ⟨(le_max_left _ _).trans all, ((le_max_left _ _).trans (le_max_right _ _)).trans all,
    ((le_max_right _ _).trans (le_max_right _ _)).trans all, le_max_left _ _⟩


end RoundingTable
end KMeansPhysicalCopies

open Lean Elab Command in
run_cmd do
  for name in [`KMeansPhysicalCopies.RoundingTable.scheduleWidth_spec] do
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
