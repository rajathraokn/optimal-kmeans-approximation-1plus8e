import OpenAIHistoryCount
import ClaudeRoundWord

namespace KMeansPhysicalCopies.GraphFromState
open KMeansRounding KMeansHistory KMeansRuntime.StateWord KMeansRuntime.Round
open KMeansRuntime.Layout KMeansRuntime.Branch KMeansRuntime.Threshold
open OAI.MetricKMedian
open RationalPhysicalKernel (enumeration copyOrder)
open scoped Classical
noncomputable section

local instance {m d : ℕ} : LinearOrder (Copy (Fin m) d) := copyOrder

theorem PhysicalInput.request_word (x : PhysicalInput d) : x.request.val.word = stateWord x.st := by
  rw [x.word_eq,stateWord_eq_layout]
  rfl

private theorem frame_graph (r : Request) (g : SparseGraph.Graph r.state.active.card r.state.active.card) :
    (r.frame g).x.raw.2.flatten = graphWord (physicalEdges (enumeration r.state.active) g) := by
  let e := enumeration r.state.active
  have hh := congrArg List.flatten (GraphOutput.rows_eq e g)
  exact hh.symm.trans (GraphOutput.expanded_graphLayout e g)

def PhysicalInput.physicalStep (x : PhysicalInput d) (b : ℚ) :=
  GeneratedHistory.step x.geom x.clock (fun s G => pivotThreshold b s.active G) x.st

/-- Atom-by-atom agreement includes the order and weights of duplicated outcomes.
The physical process uses the same OpenAI graph and action laws as the machine. -/
theorem PhysicalInput.successor_atoms (x : PhysicalInput d) (b : ℚ) (hb : 0 ≤ b) :
    (x.physicalStep b).atoms.map (fun a => (a.1,stateWord a.2)) =
      x.request.val.successors d b.num.toNat b.den := by
  unfold PhysicalInput.physicalStep GeneratedHistory.step
  rw [bind_atoms_map]
  unfold GeneratedHistory.graph openAIGraphLaw physicalEdgeLaw asHistory Request.successors
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro a _
  let G := physicalEdges (enumeration x.st.active) a.2
  let B := pivotThreshold b x.st.active G
  let t := GeneratedHistory.input x.clock x.st G
  have law := FullBranches.moments t 0
  have valid := mix_valid _ _ law.1 law.2.1
  have branch := branchAtoms_eq_inst (i₁ := inferInstance) (i₂ := copyOrder) x.st B G (FullBranches.blaw t) (FullBranches.ulaw t) valid
  change ((bind (GeneratedHistory.actions x.clock x.st G) (fun w => start (applyDraw x.st B (G,w)))).atoms.map
    (fun a => (a.1,stateWord a.2))).map _ = _
  dsimp only
  apply congrArg (List.map (fun c : ℚ × List Bool => (a.1*c.1,c.2)))
  refine branch.trans ?_
  have hcap : capOf B d = capWord d b.num.toNat b.den
      (activeRow x.m d (stateWord x.st)) (graphWord G) :=
    capOf_pivotThreshold _ x.st G b hb
  rw [hcap,frame_graph,x.request_word]
  rfl

#print axioms PhysicalInput.successor_atoms
end
end KMeansPhysicalCopies.GraphFromState
