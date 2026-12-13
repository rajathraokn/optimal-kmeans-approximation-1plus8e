import ClaudeRuntimeCompose
import ClaudeSamplerAnswer

/-!
# The composed sampler's output with the same-source answer

OpenAI's pinned Lean 4.34.1.

* `samplerAnswer_eq`: the sampler machine's answer `samplerAnswer` (`ClaudeSamplerMachine`) is the
  same-source `segmentAnswer` (`ClaudeSamplerAnswer`).
* `samplerRun_frame_segment`: the output of the sampler machine with the ticket machine as its
  table machine (`samplerRun_frame_ticket`), stated with `segmentAnswer`. Every function in its
  right-hand side is same-source, so the Lean 4.20.1 statement `StateFrameRun`
  (`ClaudeSamplerFrame`) can quote this formula. `target_of_stateFrame` turns it into
  `RandomizedMetricKMeansTarget`.
-/

namespace KMeansRuntime.Compose
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open KMeansRuntime

/-- The sampler machine's answer is the same-source `segmentAnswer`. -/
theorem samplerAnswer_eq : @Sampler.samplerAnswer = @Sampler.segmentAnswer := rfl

/-- **The composed sampler's output with the same-source answer.** The equation of
`samplerRun_frame_ticket`, with `segmentAnswer` in place of `samplerAnswer`. -/
theorem samplerRun_frame_segment
    {ctxM gsM shapeM easyM prepM pshapeM genM centersM finM : List Bool → List Bool}
    {hardB passB : List Bool → Bool}
    (e : List Bool) (gs : List (List Bool)) (M : ℕ)
    (hgs : gsM e = WordList.encode gs) (hshape : shapeM e = BinarySeed.shape [gs.length, M])
    (valid : List Bool → List Bool → Prop) (a : List Bool → List Bool)
    (atomsOf : List Bool → ℕ → List Bool → List (ℚ × List Bool)) (c d : List Bool → List Bool)
    (pass : List Bool → List Bool → Bool) (centersOf : List Bool → List Bool → List Bool)
    (B : List Bool → ℕ) (cap : List Bool → List Bool) (R W fuel : List Bool → ℕ)
    (hhard : ∀ g ∈ gs, hardB (pairBits (ctxM e, g)) = true →
      valid g (a g) ∧ (∀ t v, valid g v → ∀ p ∈ atomsOf g t v, valid g p.2) ∧
      (∀ t v, valid g v →
        genM (pairBits (c g, pairBits (t.bits, v))) = Ticket.weightStreamWord (atomsOf g t v)) ∧
      (∀ v, passB (pairBits (d g, v)) = pass g v) ∧
      (∀ v, centersM (pairBits (d g, v)) = centersOf g v) ∧
      (∀ v, valid g v → v.length ≤ B g) ∧ 2 * R g + 1 + B g ≤ (cap g).length ∧
      prepM (pairBits (ctxM e, g)) = pairBits (pairBits (cap g, pairBits (BinarySeed.shape [R g, W g],
        pairBits (pairBits (a g, c g), a g))), d g) ∧
      pshapeM (pairBits (ctxM e, g)) = BinarySeed.shape [fuel g, R g * W g])
    (bits : List Bool) :
    Sampler.samplerRun ctxM gsM shapeM hardB easyM prepM pshapeM
        (fun x => Ticket.weightsTableWord (genM x)) centersM passB finM
        (Sampler.frameWord e ++ bits) =
      ((Sampler.collectWith (Sampler.segmentAnswer (fun g => hardB (pairBits (ctxM e, g)))
          (fun g => easyM (pairBits (ctxM e, g)))
          (fun g t v => Ticket.ticketTableOf (atomsOf g t v)) a pass centersOf R W fuel)
          gs (Sampler.chunkRows M gs.length bits)).map
        (fun xs => finM (WordList.encode (xs.map pairBits)))).getD [] :=
  samplerRun_frame_ticket e gs M hgs hshape valid a atomsOf c d pass centersOf B cap R W fuel
    hhard bits

#print axioms samplerAnswer_eq
#print axioms samplerRun_frame_segment

end KMeansRuntime.Compose
