import OpenAIPaddedDraw

namespace KMeansPhysicalCopies.GraphFromState
open KMeansRounding KMeansRuntime.Layout OAI.MetricKMedian Binary Binary.Automatic

structure PhysicalInput (d : ℕ) where
  m : ℕ
  n : ℕ
  st : KMeansPhysicalCopies.State (Fin m) (Fin n) d
  geom : Geometry (Fin m)
  clock : Clock d

def PhysicalInput.request (x : PhysicalInput d) : AtCopies d :=
  ⟨⟨⟨x.m,d,x.st.active,x.geom,x.clock,x.st.mass⟩,
    List.ofFn fun c => List.ofFn fun i => decide (FullBranches.slot x.m d i ∈ x.st.old c)⟩,rfl⟩

/-- This is the existing physical state layout: row 0 is the active mask
and the subsequent rows track the surviving original copies for each client. -/
theorem PhysicalInput.word_eq (x : PhysicalInput d) : x.request.val.word =
    stateLayout x.n x.m d (fun i f j =>
      Fin.cases (decide ((f,j) ∈ x.st.active)) (fun c => decide ((f,j) ∈ x.st.old c)) i) := by
  have row (S : Finset (Copy (Fin x.m) d)) : rowLayout x.m d (fun f j => decide ((f,j) ∈ S)) =
      List.ofFn (fun k => decide (FullBranches.slot x.m d k ∈ S)) :=
    FullBranches.bword_eq S
  unfold stateLayout
  rw [List.ofFn_succ,List.flatten_cons]
  simp only [Fin.cases_zero,Fin.cases_succ,row]
  change RationalPhysicalKernel.CopyList.view x.st.active ++ _ = _
  exact congrArg (fun a => a ++ x.request.val.oldRows.flatten) (mask_eq x.request.val.state)
  
noncomputable def PhysicalInput.program (d p q : ℕ) :
    PolyProgram (encodePair (fun x : PhysicalInput d => encodeRequest x.request) id) id
    (fun z : PhysicalInput d × List Bool => KMeansRuntime.Sampler.encodeOutcome
      (z.1.request.val.pick d p q (z.2.take (bitsNeeded z.1.request.val d p q)))) :=
  (fixedDraw d p q).recode (fun z => (z.1.request,z.2)) (fun _ => rfl) (fun _ => rfl)

#print axioms PhysicalInput.word_eq
#print axioms PhysicalInput.program
end KMeansPhysicalCopies.GraphFromState
