import OpenAIGeneratedRoundBridge

namespace KMeansPhysicalCopies.GraphFromState
open KMeansHistory KMeansRuntime KMeansRuntime.StateWord OAI.MetricKMedian Binary Binary.Automatic

theorem PhysicalInput.physical_width (x : PhysicalInput d) (b : ℚ) (hb : 0 ≤ b) :
    bitsNeeded x.request.val d b.num.toNat b.den = Nat.log2 (ticketDen (x.physicalStep b))+1 := by
  simp only [bitsNeeded,ticketDen,Request.law_atoms,← x.successor_atoms b hb,List.map_map,Function.comp_def]

end KMeansPhysicalCopies.GraphFromState
