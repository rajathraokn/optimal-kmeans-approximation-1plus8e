import OpenAIOneRoundDraw
import RandomFairBits
import OpenAITicketRank

namespace KMeansPhysicalCopies.GraphFromState
open KMeansRuntime KMeansRuntime.Branch KMeansRuntime.Threshold KMeansHistory
open OAI.MetricKMedian Binary Binary.Automatic

private def push {X Y : Type} (f : X → Y) (l : KMeansHistory.Law X) : KMeansHistory.Law Y where
  atoms := l.atoms.map fun x => (x.1,f x.2)
  nonneg := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact l.nonneg b hb
  total := by simpa only [List.map_map,Function.comp_def] using l.total

private noncomputable def branchLaw (f : FullBranches.Frame) (d p q : ℕ) :
    KMeansHistory.Law (List Bool) :=
  let x := f.x
  let g := x.raw.2.flatten
  let cap := capWord d p q (f.stateWord.take (x.m*d)) g
  let mb := FullBranches.moments x 0
  let src := mixBranches (FullBranches.blaw x) (FullBranches.ulaw x)
  push (Sum.elim (fun t => succBal x.m d cap f.stateWord g (FullBranches.bword t))
    (fun t => succUnbal x.m d cap f.stateWord g (FullBranches.uword t)))
    (asHistory src (mix_valid _ _ mb.1 mb.2.1))

noncomputable def Request.law (r : Request) (d p q : ℕ) : KMeansHistory.Law (List Bool) :=
  KMeansHistory.bind (asHistory (integerLawAtoms r.state.law) (integerLawAtoms_valid r.state.law))
    (fun g => branchLaw (r.frame g) d p q)

theorem Request.law_atoms (r : Request) (d p q : ℕ) : (r.law d p q).atoms = r.successors d p q := by
  unfold Request.law Request.successors KMeansHistory.bind
  apply List.flatMap_congr
  intro a _
  change ((branchLaw (r.frame a.2) d p q).atoms.map (fun x => (a.1*x.1,x.2))) = _
  simp only [branchLaw,push,asHistory,mixBranches,branchAtoms,
    FullBranches.bAtoms,FullBranches.uAtoms,List.map_append,List.map_map,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,mul_one]
  rfl

noncomputable def widthProgram (d p q : ℕ) :
    PolyProgram (fun r : Request => enc r.raw) id
    (fun r => (KMeansHistory.ticketDen (r.law d p q)).bits) := by
  let prog := ((roundProgram d p q).comp (MachineInterop.fromRecovery Ticket.toAtomsWord_computes)).comp
    (MachineInterop.fromRecovery Ticket.atomDenWord_computes)
  exact prog.congr _ (fun r => by
    change Ticket.atomDenWord (Ticket.toAtomsWord (physicalRoundStream d p q (Ticket.atomsWord r.outerAtoms))) = _
    rw [r.round_eq,Ticket.toAtomsWord_weightStreamWord,Ticket.atomDenWord_atomsWord]
    simp only [ticketDen,r.law_atoms,Ticket.ticketDenOf])

theorem Request.width_bound (r : Request) (d p q : ℕ) :
    Nat.log2 (ticketDen (r.law d p q))+1 ≤ (widthProgram d p q).sizeBound.eval (enc r.raw).length := by
  rw [← Ticket.bits_length_log2 (ticketDen_pos _)]
  exact (widthProgram d p q).length_bound r

#print axioms Request.width_bound
end KMeansPhysicalCopies.GraphFromState
