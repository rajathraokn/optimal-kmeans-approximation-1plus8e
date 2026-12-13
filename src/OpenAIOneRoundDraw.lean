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

theorem Request.draw_eq (r : Request) (d p q : ℕ) (bits : List Bool) :
    physicalRoundDraw d p q (pairBits (Ticket.atomsWord r.outerAtoms,bits)) =
      Sampler.encodeOutcome (Sampler.pick (Ticket.ticketTableOf (r.successors d p q)) (Sampler.fairValue bits)) :=
  physicalRoundDraw_spec r.state.m d p q r.word bits (integerLawAtoms r.state.law)
    (fun g => (r.frame g).x.raw.2.flatten) (fun g => FullBranches.bAtoms (r.frame g).x)
    (fun g => FullBranches.uAtoms (r.frame g).x)

private theorem pairEq (a b : List Bool) : encodePair id id (a,b) = pairBits (a,b) := by
  have hh : quote a = a.flatMap (fun x => [true,x]) ++ [false] := by
    induction a with
    | nil => rfl
    | cons h t ih => simp only [quote,List.flatMap_cons,List.cons_append,List.nil_append,ih]
  simp only [encodePair,id_eq,pairBits,hh]

/-- At fixed copy count and threshold parameters, compute the accepted
successor word or the rejection word for one fair-bit block. The distribution
tables are derived from the distance matrix, mask and clock. -/
noncomputable def drawProgram (d p q : ℕ) :
    PolyProgram (encodePair (fun r : {r : Request // r.state.Δ=d} => enc r.val.raw) id) id
    (fun z : {r : Request // r.state.Δ=d} × List Bool =>
      Sampler.encodeOutcome (Sampler.pick (Ticket.ticketTableOf (z.1.val.successors d p q))
        (Sampler.fairValue z.2))) := by
  let pre : PolyProgram (encodePair (fun r : {r : Request // r.state.Δ=d} => enc r.val.raw) id) id
      (fun z : {r : Request // r.state.Δ=d} × List Bool => pairBits (Ticket.atomsWord z.1.val.outerAtoms,z.2)) :=
    (outerProgram.product (PolyProgram.identity id)).recode (fun z => (z.1.val,z.2))
      (fun _ => rfl) (fun z => pairEq _ _)
  exact (pre.comp (MachineInterop.fromRecovery (physicalRoundDraw_computes d p q))).congr _
    (fun z => z.1.val.draw_eq d p q z.2)

#print axioms Request.draw_eq
#print axioms drawProgram
end KMeansPhysicalCopies.GraphFromState
