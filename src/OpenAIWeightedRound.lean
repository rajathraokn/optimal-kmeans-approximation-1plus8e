import OpenAIGraphFromState
import OpenAIGraphRows
import OpenAIRoundPayload
import PhysicalRoundWeightMachine
import ClaudeTicketMachine
import ClaudeSamplerMachine

namespace KMeansPhysicalCopies.GraphFromState
open KMeansRounding OAI.MetricKMedian Binary Binary.Automatic SparseIntegerLaw.BinarySparse
open SparseGraph.ListOperation KMeansRuntime.Branch
open RationalPhysicalKernel (enumeration)
open FullBranches (Frame)
open OAI.MetricKMedianRecovery (pairBits)

structure Request where
  state : State
  oldRows : List (List Bool)

def Request.word (r : Request) := RationalPhysicalKernel.CopyList.view r.state.active ++ r.oldRows.flatten
abbrev RequestRaw := RationalPhysicalKernel.CopyGraphProgram.Raw × (ℚ × ℚ) × List Bool
def Request.raw (r : Request) : RequestRaw :=
  (r.state.input.raw,(r.state.clock.p,r.state.clock.φ),r.word)

noncomputable def Request.frame (r : Request) (g : SparseGraph.Graph r.state.active.card r.state.active.card) : Frame :=
  ⟨⟨r.state.m,r.state.Δ,r.state.active,physicalEdges (enumeration r.state.active) g,
    r.state.clock.p,r.state.clock.φ,r.state.clock.nonnegative,r.state.clock.boost.1,r.state.clock.legal⟩,r.word⟩

def makeFrame (x : RequestRaw × Table) : FullBranches.FrameRaw :=
  let mask := x.1.1.2
  let rows := GraphOutput.rows ((indices mask,RationalPhysicalKernel.CopyList.active mask),x.2)
  ((((x.1.1.1.1.2,x.1.2.1),mask),rows),(x.1.1.1.2.map fun _ => true,x.1.2.2))

@[fun_prop] theorem makeFrame_poly : Poly makeFrame := by
  unfold makeFrame
  have unary : Poly (fun x : RequestRaw × Table => x.1.1.1.2.map fun _ => true) := by
    apply Poly.list_map <;> fun_prop
  fun_prop

theorem mask_eq (s : State) : RationalPhysicalKernel.CopyList.view s.active =
    List.ofFn (fun k : Fin (s.m*s.Δ) => decide (FullBranches.slot s.m s.Δ k ∈ s.active)) := by
  simp only [RationalPhysicalKernel.CopyList.view,setView,Finset.mem_map_equiv,FullBranches.slot]

theorem Request.makeFrame_eq (r : Request) (g : SparseGraph.Graph r.state.active.card r.state.active.card) :
    makeFrame (r.raw,view g) = (r.frame g).raw := by
  have idx : indices (RationalPhysicalKernel.CopyList.view r.state.active) =
      List.range (r.state.m*r.state.Δ) := by simp only [indices,mask_eq,List.length_ofFn]
  have rwG := GraphOutput.rows_eq (enumeration r.state.active) g
  simp only [makeFrame,Request.raw,State.input,RationalPhysicalKernel.CopyGraphProgram.Input.raw,idx,
    RationalPhysicalKernel.CopyList.active_view,List.map_ofFn,Function.comp_def,List.ofFn_const]
  change ((((_,_,_),_),GraphOutput.rows _),_) = _
  change GraphOutput.rows ((List.range (r.state.m*r.state.Δ),
    List.ofFn (fun j => (RationalPhysicalKernel.CopyList.rank (enumeration r.state.active j).val).val)),view g) = _ at rwG
  rw [rwG,mask_eq]
  rfl

def attach (x : RequestRaw × Data Table) : LawData × List FullBranches.FrameRaw :=
  (x.2.1, x.2.2.map fun g => makeFrame (x.1,g))

@[fun_prop] theorem attach_poly : Poly attach := by
  unfold attach
  apply Poly.pair
  · fun_prop
  · apply Poly.list_map <;> fun_prop

noncomputable def Request.frames (r : Request) : LawData × List Frame :=
  (r.state.table.1,r.state.law.states.toList.map r.frame)

private def dummy : Frame where
  x := ⟨0,0,∅,∅,0,0,le_rfl,le_rfl,by norm_num⟩
  stateWord := []

noncomputable def framesProgram : PolyProgram (fun r : Request => enc r.raw)
    (encodePair el (encodeList (fun f : Frame => enc f.raw))) Request.frames := by
  let ctx : PolyProgram (fun r : Request => enc r.raw) enc Request.raw :=
    (PolyProgram.identity enc).recode Request.raw (fun _ => rfl) (fun _ => rfl)
  let get : PolyProgram (fun r : Request => enc r.raw) (fun s : State => s.input.encode) Request.state :=
    (PolyProgram.fst enc enc).recode Request.raw (fun _ => rfl) (fun _ => rfl)
  let a := (ctx.fanout (get.comp program)).comp attach_poly.program
  exact a.recode id (fun _ => rfl) (fun r => by
    change encodePair el (encodeList enc) (attach (r.raw,r.state.table)) = _
    have same : attach (r.raw,r.state.table) =
        (r.frames.1,r.frames.2.map Frame.raw) := by
      simp only [attach,Request.frames,State.table,List.map_map,Function.comp_def,Request.makeFrame_eq]
    rw [same]
    unfold encodePair
    rw [RoundingProgram.encodeList_map])

noncomputable def Request.outerAtoms (r : Request) :=
  (integerLawAtoms r.state.law).map (fun a => (a.1,(r.frame a.2).payload))

noncomputable def outerProgram : PolyProgram (fun r : Request => enc r.raw) id
    (fun r => KMeansRuntime.Ticket.atomsWord r.outerAtoms) := by
  let gen := framesProgram.comp ((PolyProgram.identity el).product (FullBranches.payloadProgram.listMap dummy))
  exact (gen.comp SparseOutput.atomsProgram).congr _ (fun r => by
    apply congrArg KMeansRuntime.Ticket.atomsWord
    change SparseOutput.weightsAndWords (_, (r.state.law.states.toList.map r.frame).map Frame.payload) = _
    rw [List.map_map]
    exact SparseOutput.weightsAndWords_raw r.state.law (fun g => (r.frame g).payload))

noncomputable def roundProgram (d p q : ℕ) :=
  outerProgram.comp (MachineInterop.fromRecovery (physicalRoundStream_computes d p q))

#print axioms framesProgram
#print axioms outerProgram
#print axioms roundProgram
end KMeansPhysicalCopies.GraphFromState
