import OpenAIPhysicalActionProgram
import OpenAIMachineInterop
import BranchWeightStreamMachine

namespace KMeansPhysicalCopies.FullBranches
open OAI.MetricKMedian Binary Binary.Automatic KMeansRuntime.Branch
open OAI.MetricKMedianRecovery.BitMachine

structure Frame where
  x : Input
  stateWord : List Bool

abbrev FrameRaw := Raw × (List Bool × List Bool)
def Frame.raw (f : Frame) : FrameRaw := (f.x.raw,(List.replicate f.x.m true,f.stateWord))

noncomputable def Frame.payload (f : Frame) :=
  branchInput f.x.m f.stateWord f.x.raw.2.flatten (bAtoms f.x) (uAtoms f.x)

def pack (t : FrameRaw × (List Bool × List Bool)) : List Bool :=
  WordList.encode [WordList.encode [t.1.2.1,t.1.2.2,t.1.1.2.flatten],t.2.1,t.2.2]

@[fun_prop] theorem pack_poly : Poly pack := by
  have flat : Poly (fun t : FrameRaw × (List Bool × List Bool) => t.1.1.2.flatMap id) := by
    apply Poly.list_flatMap <;> fun_prop
  unfold pack
  simp only [← List.flatMap_id]
  fun_prop

noncomputable def payloadProgram : PolyProgram (fun f : Frame => enc f.raw) enc Frame.payload := by
  let base : PolyProgram (fun f : Frame => enc f.raw) enc Frame.raw :=
    (PolyProgram.identity enc).recode Frame.raw (fun _ => rfl) (fun _ => rfl)
  let get : PolyProgram (fun f : Frame => enc f.raw) (fun x : Input => enc x.raw) Frame.x :=
    (PolyProgram.fst enc enc).recode Frame.raw (fun _ => rfl) (fun _ => rfl)
  let b := get.comp balancedProgram |>.comp BooleanLists.packProgram
  let u := get.comp unbalancedProgram |>.comp BooleanLists.packProgram
  exact ((base.fanout (b.fanout u)).comp pack_poly.program).congr _ (fun _ => rfl)

#print axioms payloadProgram
end KMeansPhysicalCopies.FullBranches
