import OpenAIProposalVectors

namespace KMeansPhysicalCopies.FullBranches
open KMeansRounding Finset KMeansRuntime.Branch KMeansRuntime.Layout OAI.MetricKMedian Binary Binary.Automatic

def bword {m Δ : ℕ} (T : Finset (Copy (Fin m) Δ)) :=
  rowLayout m Δ fun f j => decide ((f,j) ∈ T)

def uword {m Δ : ℕ} (T : Finset (Action (Fin m) Δ)) :=
  actionLayout m Δ (fun f j => decide (((f,j),none) ∈ T))
    (fun f j f' j' => decide (((f,j),some (f',j')) ∈ T))

theorem bword_eq {m Δ : ℕ} (T : Finset (Copy (Fin m) Δ)) :
    bword T = List.ofFn fun i => decide (slot m Δ i ∈ T) := by
  exact ofFn_prod (fun f j => decide ((f,j) ∈ T))

theorem uword_eq {m Δ : ℕ} (T : Finset (Action (Fin m) Δ)) :
    uword T = List.ofFn fun i => decide (action m Δ i ∈ T) := by
  let row (h : Copy (Fin m) Δ) := decide ((h,none) ∈ T) ::
    rowLayout m Δ (fun f j => decide ((h,some (f,j)) ∈ T))
  have hr (h : Copy (Fin m) Δ) : row h = List.ofFn (fun j => decide ((h,optionSlot m Δ j) ∈ T)) := by
    rw [List.ofFn_succ]
    change decide ((h,none) ∈ T) :: _ = _
    simp only [optionSlot,Equiv.trans_apply,finSuccEquiv_zero,Equiv.optionCongr_apply,Option.map_none,
      finSuccEquiv_succ,Option.map_some]
    apply congrArg (List.cons _)
    exact ofFn_prod (fun f j => decide ((h,some (f,j)) ∈ T))
  have hs : (List.ofFn fun f => (List.ofFn fun j => row (f,j)).flatten).flatten =
      (List.ofFn fun i => row (slot m Δ i)).flatten := by
    rw [← ofFn_prod (fun f j => row (f,j)), List.flatten_flatten, List.map_ofFn]
    rfl
  change (List.ofFn fun f => (List.ofFn fun j => row (f,j)).flatten).flatten = _
  rw [hs]
  simp_rw [hr]
  exact ofFn_prod (fun h j => decide ((slot m Δ h,optionSlot m Δ j) ∈ T))

noncomputable def bAtoms (x : Input) := (blaw x).map (fun a => (a.1,bword a.2))
noncomputable def uAtoms (x : Input) := (ulaw x).map (fun a => (a.1,uword a.2))

noncomputable def balancedProgram : PolyProgram (fun x : Input => enc x.raw) id
    (fun x => KMeansRuntime.Ticket.atomsWord (bAtoms x)) := by
  let prep : PolyProgram (fun x : Input => enc x.raw) SparseBernoulli.Program.Input.encode
      (fun x => x.bal.input) :=
    rawB_poly.program.recode Input.raw (fun _ => rfl) (fun x => congrArg enc (rawB_eq x))
  exact (prep.comp (ActionOutput.program 4)).congr _ (fun x => by
    apply congrArg KMeansRuntime.Ticket.atomsWord
    rw [bAtoms,blaw]
    simp only [bword_eq]
    exact (openAIActionLaw_words x.bal.S x.bal.order x.bal.p x.bal.range 4).symm)

noncomputable def unbalancedProgram : PolyProgram (fun x : Input => enc x.raw) id
    (fun x => KMeansRuntime.Ticket.atomsWord (uAtoms x)) := by
  let prep : PolyProgram (fun x : Input => enc x.raw) SparseBernoulli.Program.Input.encode
      (fun x => x.unbal.input) :=
    rawU_poly.program.recode Input.raw (fun _ => rfl) (fun x => congrArg enc (rawU_eq x))
  exact (prep.comp (ActionOutput.program 4)).congr _ (fun x => by
    apply congrArg KMeansRuntime.Ticket.atomsWord
    rw [uAtoms,ulaw]
    simp only [uword_eq]
    exact (openAIActionLaw_words x.unbal.S x.unbal.order x.unbal.p x.unbal.range 4).symm)

#print axioms balancedProgram
#print axioms unbalancedProgram
end KMeansPhysicalCopies.FullBranches
