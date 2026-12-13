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

private theorem rank_eq (xs : List ℕ) (v : ℕ) :
    Sampler.rank xs v = OpenAITicketRank.rank xs v := by
  induction xs generalizing v with
  | nil => rfl
  | cons w xs ih => simp only [Sampler.rank,OpenAITicketRank.rank,ih]

theorem Request.pick_eq (r : Request) (d p q v : ℕ) :
    Sampler.pick (Ticket.ticketTableOf (r.successors d p q)) v = sampleBlock (r.law d p q) v := by
  rw [← r.law_atoms]
  unfold Sampler.pick
  rw [rank_eq]
  exact (OpenAITicketRank.sampleBlock_eq_rank (r.law d p q) v).symm

/-- Count actual uniform bit strings in the order used by the word machine.
The induction is the one in the project's ClaudeSamplerBridge.sum_fairValue. -/
private theorem sum_values (b : ℕ) (g : ℕ → ℝ) :
    ∑ s : Fin b → Bool, g (Sampler.fairValue (List.ofFn s)) = ∑ i ∈ Finset.range (2^b), g i := by
  induction b generalizing g with
  | zero => simp [Sampler.fairValue]
  | succ b ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (b+1) => Bool))
      (fun s => g (Sampler.fairValue (List.ofFn s))), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,Sampler.fairValue,List.length_ofFn]
    simp only [ite_true,Bool.false_eq_true,ite_false]
    rw [ih g,ih (fun i => g (2^b+i)),pow_succ,Nat.mul_two,Finset.sum_range_add]
    ring

noncomputable def Request.pick (r : Request) (d p q : ℕ) (bits : List Bool) :=
  Sampler.pick (Ticket.ticketTableOf (r.successors d p q)) (Sampler.fairValue bits)

theorem Request.exact_block (r : Request) (d p q : ℕ) (f : Option (List Bool) → ℝ) (zero : f none=0) :
    let l := r.law d p q
    let b := Nat.log2 (ticketDen l)+1
    (∑ s : Fin b → Bool, f (r.pick d p q (List.ofFn s)))/(2:ℝ)^b =
       (ticketDen l:ℝ)/(2:ℝ)^b * expect l (fun s => f (some s)) := by
  dsimp only
  simp only [Request.pick,r.pick_eq]
  rw [sum_values _ (fun i => f (sampleBlock (r.law d p q) i)),← fairWord_mean]
  exact one_block_exact (r.law d p q) f zero

theorem Request.accepts_half (r : Request) (d p q : ℕ) :
    let b := Nat.log2 (ticketDen (r.law d p q))+1
    (1/2:ℝ) ≤ (∑ s : Fin b → Bool, if (r.pick d p q (List.ofFn s)).isSome then (1:ℝ) else 0)/(2:ℝ)^b := by
  dsimp only
  simp only [Request.pick,r.pick_eq]
  rw [sum_values _ (fun i => if (sampleBlock (r.law d p q) i).isSome then (1:ℝ) else 0),← fairWord_mean]
  exact block_accepts_half _

#print axioms Request.exact_block
#print axioms Request.accepts_half
#print axioms Request.width_bound
end KMeansPhysicalCopies.GraphFromState
