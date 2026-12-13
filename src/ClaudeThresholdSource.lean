import ClaudeBranchSource

/-!
# The threshold cap of an executed round, as a word function

Same-source file, compiled with OpenAI's pinned Lean 4.34.1 and with the project's Lean 4.20.1.
It imports only `ClaudeBranchSource` (and through it `Mathlib.Data.Rat.Defs` and
`ClaudeStateLayout`). Definitions only.

In the program, an executed round `orderedRound S geom clock thr` draws a graph `G` and runs the
branch laws with the threshold `B := pivotThreshold b S.active G`, where
`b = A.plan.schedule.threshold A.plan.error` (`formal-endpoint/RandomizedAlgorithm.lean`). The
word machines of the branch (`ClaudeBranchSource`) take `B` only through one natural number
`cap` with `B * Δ < r ↔ cap ≤ r` for every natural `r`. This file computes that number from the
active row `a` of the state word and the graph word `gw` (`graphLayout`), for a rational
`b = p / q`.

* `deficit Δ a recs`: the sum, over the active sources `h` (bit `a_h`), of `Δ - c_h` (truncated
  subtraction), where `c_h = countRow r_h` is the number of active recipients of `h` (the recipient
  row `r_h` is the graph row of `h` restricted to the active copies, `recRows`).
* `thresholdCap Δ p q D = max Δ (p * D / q) + 1`.
* `capWord Δ p q a gw`: `thresholdCap` of the deficit of the recipient rows
  `recRows a (chunks |a| gw)`, the same rows that `succBal` and `succUnbal` read.

Why this is the cap (proved in `formal-endpoint/ClaudeThresholdBridge.lean`): for `Δ > 0`,
`pivotThreshold b A G * Δ = max Δ (b * D)` with `D = ∑ h ∈ A, (Δ - c_h)`, because
`max (1 - c / Δ) 0 * Δ = max (Δ - c) 0`; with `b = p / q` and `0 < q`,
`max Δ (b * D) < r ↔ Δ < r ∧ p * D < q * r ↔ max Δ (p * D / q) + 1 ≤ r`. For `Δ = 0` there are no
copies, the threshold is `1`, `1 * 0 < r ↔ 1 ≤ r`, and `thresholdCap 0 p q 0 = 1`.
-/

namespace KMeansRuntime.Threshold
open KMeansRuntime.Branch

/-- The deficit of the active row `a` with the recipient rows `recs`: over the active sources,
the sum of `Δ` minus the number of active recipients, truncated at `0`. -/
def deficit (Δ : Nat) (a : List Bool) (recs : List (List Bool)) : Nat :=
  (List.zipWith (fun ah r => if ah then Δ - countRow r else 0) a recs).sum

/-- The cap of the deficit `D` for the threshold constant `p / q`. -/
def thresholdCap (Δ p q D : Nat) : Nat := max Δ (p * D / q) + 1

/-- The threshold cap of an executed round from the active row `a` of the state word and the
graph word `gw`: `B * Δ < r ↔ capWord Δ p q a gw ≤ r` for `B = pivotThreshold (p / q) A G`. -/
def capWord (Δ p q : Nat) (a gw : List Bool) : Nat :=
  thresholdCap Δ p q (deficit Δ a (recRows a (chunks a.length gw)))

#print axioms deficit
#print axioms thresholdCap
#print axioms capWord

end KMeansRuntime.Threshold
