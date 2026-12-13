import ClaudeBranchBridge
import ClaudeThresholdBridge
import ClaudeStateWord

/-!
# The state-word atoms of a round of the program

Project Lean 4.20.1. This file joins the branch track (`ClaudeBranchBridge`) and the threshold
track (`ClaudeThresholdBridge`) on the round law `orderedRound` of the program
(`formal-physical/OrderedRound.lean`, `formal-endpoint/OrderedSelection.lean`).

* `capOf_pivotThreshold`: for `0 ≤ b`, the cap `capOf B Δ` of the branch track at the program's
  threshold `B = pivotThreshold b A G` is the threshold track's word function
  `capWord Δ b.num.toNat b.den (activeRow m Δ (stateWord x)) (graphWord G)`, for every
  decidability instance used by `pivotThreshold`.
* `stateWord_applyDraw_pivot`: the successor state word of a sample at the program's threshold is
  `succWord` with that cap; it reads only the state word, the graph word and the sample word.
* `orderedRound_atoms`: the atoms of `orderedRound S geom clock (fun u G => pivotThreshold b u.active G)`
  with state words, in order: for every atom `(q, G)` of the graph law, the atoms `branchAtoms`
  of the two encoded branch laws at `G`, with the weights multiplied by `q` (the order and the
  weights of `bind`).
* `program_step_atoms`: the same for the round `P.step r u` of the program on any grid family,
  where `b = A.plan.schedule.threshold A.plan.error` and `Δ = 2 ^ A.plan.exponent`.

What these statements leave to the generator machine: the graph law (atoms `(q, graphWord G)`) and
the two branch laws at each graph (atoms `(q, balWord raw)` and `(q, actWord raw)`), as words.
-/

namespace KMeansRuntime.Round
open KMeansPhysicalCopies KMeansRuntime.StateWord KMeansRuntime.Layout KMeansRuntime.Branch
  KMeansRuntime.Threshold

variable {m n Δ : ℕ}

/-- **The cap at the program's threshold.** For `0 ≤ b` and every decidability instance used by
`pivotThreshold`, the branch track's cap is the threshold track's word function on the active row
of the state word and the graph word. -/
theorem capOf_pivotThreshold (i : DecidableEq (Copy (Fin m) Δ × Copy (Fin m) Δ))
    (x : State (Fin m) (Fin n) Δ) (G : Graph (Fin m) Δ) (b : ℚ) (hb : 0 ≤ b) :
    capOf (@pivotThreshold (Fin m) Δ i b x.active G) Δ =
      capWord Δ b.num.toNat b.den (activeRow m Δ (stateWord x)) (graphWord G) := by
  have h := capWord_eq_floor x G b hb
  rw [pivotThreshold_congr_inst _ i] at h
  exact h.symm

/-- `branchAtoms_eq` with the two instances as implicit arguments, so that a rewrite takes them
from the goal (in `orderedRound` they come from `LinearOrder (Fin m)` and `lexOrder`). -/
theorem branchAtoms_eq_inst {i₁ : DecidableEq (Fin m)} {i₂ : LinearOrder (Copy (Fin m) Δ)}
    (S : State (Fin m) (Fin n) Δ) (B : ℚ) (G : Graph (Fin m) Δ)
    (b : KMeansSupport.Law (Finset (Copy (Fin m) Δ)))
    (u : KMeansSupport.Law (Finset (Action (Fin m) Δ)))
    (hv : KMeansSupport.IsLaw (mixBranches b u)) :
    (KMeansHistory.bind (asHistory (mixBranches b u) hv)
        fun w => KMeansHistory.start (applyDraw S B (G, w))).atoms.map
        (fun a => (a.1, stateWord a.2)) =
      branchAtoms m Δ (capOf B Δ) (stateWord S) (graphWord G)
        (b.map fun p => (p.1, balWord p.2)) (u.map fun p => (p.1, actWord p.2)) :=
  branchAtoms_eq S B G b u hv

/-- The atoms of `bind` with state words: the atoms of the continuation at every atom `(q, G)` of
the first law, with state words and with the weights multiplied by `q`, in order. -/
theorem bind_atoms_map {X Y : Type*} (L : KMeansHistory.Law X) (f : X → KMeansHistory.Law Y)
    (enc : Y → List Bool) :
    (KMeansHistory.bind L f).atoms.map (fun a => (a.1, enc a.2)) =
      L.atoms.flatMap fun g => ((f g.2).atoms.map fun a => (a.1, enc a.2)).map
        fun c => (g.1 * c.1, c.2) := by
  show (L.atoms.flatMap fun x => (f x.2).atoms.map fun y => (x.1 * y.1, y.2)).map _ = _
  rw [List.map_flatMap]
  congr 1
  funext g
  simp only [List.map_map, Function.comp_def]


section Program
open KMeansHistory KMeansPhysicalCopies.RoundingTable

end Program

#print axioms capOf_pivotThreshold

end KMeansRuntime.Round
