import OpenAIRoundProbability

namespace KMeansPhysicalCopies.GraphFromState
open KMeansHistory KMeansRuntime OAI.MetricKMedian Binary Binary.Automatic

abbrev AtCopies (d : ℕ) := {r : Request // r.state.Δ=d}
abbrev encodeRequest {d} (r : AtCopies d) := enc r.val.raw

noncomputable def bitsNeeded (r : Request) (d p q : ℕ) := Nat.log2 (ticketDen (r.law d p q))+1

noncomputable def budget (d p q : ℕ) : Polynomial ℕ := (widthProgram d p q).sizeBound

end KMeansPhysicalCopies.GraphFromState
