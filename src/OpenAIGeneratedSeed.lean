import OpenAIGeneratedRoundBridge

namespace KMeansPhysicalCopies.GraphFromState
open KMeansHistory KMeansRuntime KMeansRuntime.StateWord OAI.MetricKMedian Binary Binary.Automatic

theorem PhysicalInput.pick_state (x : PhysicalInput d) (b : ℚ) (hb : 0 ≤ b) (bits : List Bool) :
    x.request.val.pick d b.num.toNat b.den bits =
      (sampleBlock (x.physicalStep b) (Sampler.fairValue bits)).map stateWord := by
  unfold Request.pick
  rw [←x.successor_atoms b hb,←Compose.codedTable_eq_ticketTableOf,Sampler.pick_codedTable]

theorem PhysicalInput.physical_width (x : PhysicalInput d) (b : ℚ) (hb : 0 ≤ b) :
    bitsNeeded x.request.val d b.num.toNat b.den = Nat.log2 (ticketDen (x.physicalStep b))+1 := by
  simp only [bitsNeeded,ticketDen,Request.law_atoms,← x.successor_atoms b hb,List.map_map,Function.comp_def]

/-- Single-block fair-bit implementation on actual physical states, with the
same rejecting ranks as sampleBlock. The proof covers every tape, including
short or oversized words. -/
noncomputable def physicalDraw (d : ℕ) (b : ℚ) (hb : 0 ≤ b) :
    PolyProgram (encodePair (fun x : PhysicalInput d => encodeRequest x.request) id) id
      (fun z : PhysicalInput d × List Bool =>
        let l := z.1.physicalStep b
        let bits := z.2.take (Nat.log2 (ticketDen l)+1)
        Sampler.encodeOutcome ((sampleBlock l (Sampler.fairValue bits)).map stateWord)) :=
  (PhysicalInput.program d b.num.toNat b.den).congr _ (fun z => by
    dsimp only
    rw [z.1.pick_state b hb,z.1.physical_width b hb])

#print axioms physicalDraw
end KMeansPhysicalCopies.GraphFromState
