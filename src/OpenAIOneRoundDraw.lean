import OpenAIWeightedRound

namespace KMeansPhysicalCopies.GraphFromState
open KMeansRuntime KMeansRuntime.Branch KMeansRuntime.Threshold OAI.MetricKMedian Binary Binary.Automatic
open OAI.MetricKMedianRecovery (pairBits)

/-- Weighted successor words under the generated graph law and the two
generated action laws. Repeated successors retain their individual weights. -/
noncomputable def Request.successors (r : Request) (d p q : ℕ) :=
  (integerLawAtoms r.state.law).flatMap fun a =>
    let f := r.frame a.2
    let gw := f.x.raw.2.flatten
    (branchAtoms r.state.m d (capWord d p q (r.word.take (r.state.m*d)) gw) r.word gw
      (FullBranches.bAtoms f.x) (FullBranches.uAtoms f.x)).map (fun c => (a.1*c.1,c.2))

theorem Request.round_eq (r : Request) (d p q : ℕ) :
    physicalRoundStream d p q (Ticket.atomsWord r.outerAtoms) = Ticket.weightStreamWord (r.successors d p q) :=
  physicalRoundStream_spec r.state.m d p q r.word (integerLawAtoms r.state.law)
    (fun g => (r.frame g).x.raw.2.flatten) (fun g => FullBranches.bAtoms (r.frame g).x)
    (fun g => FullBranches.uAtoms (r.frame g).x)

end KMeansPhysicalCopies.GraphFromState
