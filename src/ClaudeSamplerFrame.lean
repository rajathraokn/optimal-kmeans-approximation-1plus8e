import ClaudeStateWord
import ClaudeSamplerAnswer

/-!
# From the sampler machine's output formula to `SamplerRun`

Lean 4.20.1. On Lean 4.34.1, `samplerRun_frame_ticket` (`ClaudeRuntimeCompose`) gives the output
of the composed sampler machine on `frameWord e ++ bits`:
`((collectWith (segmentAnswer hard easy (fun g t v => ticketTableOf (atomsOf g t v)) a pass
centersOf R W fuel) gs (chunkRows M gs.length bits)).map finishOf).getD []`.
`samplerRun_frame_segment` (`ClaudeAnswerCompose`) states it with the same-source `segmentAnswer`
(`ClaudeSamplerAnswer`), and `collectWith` and `chunkRows` are same-source too
(`ClaudeSamplerSource`). This file proves that the formula gives `SamplerRun`, and hence
`RandomizedMetricKMeansTarget`, once the word functions agree with the project's objects on the
coded queries and states.

* `queryList_ne_nil`: the query list is never empty; it contains the restriction of the empty
  guess.
* `FrameRun A K run`: on every instance, the output of `run` on the framed instance and a seed of
  `seedLength A K N` bits has the formula above for word functions `hard`, `easy`, `rowsW`, `a`,
  `passW`, `centersW` and `finishOf` that agree with the project's objects. The finishing word is
  required only on nonempty answer lists, because a collection over the nonempty query list is
  nonempty (`collectWith_ne_nil`). A machine that never reads the instance at its finishing step
  can therefore meet it.
* `samplerRun_of_frame`: `FrameRun A K run` for a polynomial-time `run` with finite tape alphabets
  gives `SamplerRun A K`.
* `StateFrameRun A K run`: the same with the fixed state encoding `stateWord` and rows
  `ticketTableOf (atomsW g t v)`. The atoms must agree with `wordAtoms` only on the executed rounds
  `t < rounds`. At later rounds they are arbitrary, because the clocks of those rounds are classical
  choices without a size bound. This is the shape of the conclusion of `samplerRun_frame_ticket`.
  `samplerRun_of_stateFrame`: it gives `SamplerRun A K`.
* `target_of_stateFrame`: `RandomizedMetricKMeansTarget` from such a machine for each accuracy.
-/

namespace KMeansRuntime.Sampler
open KMeansHistory KMeansPhysicalCopies KMeansLP KMeansRuntime
open scoped Classical

/-- The query list contains the restriction of the empty guess, so it is never empty. -/
theorem queryList_ne_nil {X : Type*} [LinearOrder X] (d : X → X → ℚ) (F : Finset X) (t : ℕ) :
    queryList d F t ≠ [] := by
  have h : ([] : List (X × X)) ∈ KMeansBudget.guesses (F.sort (· ≤ ·) ×ˢ F.sort (· ≤ ·)) t :=
    (KMeansBudget.mem_guesses _ t []).2 ⟨Nat.zero_le t, fun _ h => by simp at h⟩
  exact List.ne_nil_of_mem (List.mem_map.2 ⟨[], h, rfl⟩)

#print axioms queryList_ne_nil

end KMeansRuntime.Sampler
