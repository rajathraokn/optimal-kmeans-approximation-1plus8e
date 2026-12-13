import OpenAIGeneratedSeed
import OpenAIUniformBlockBudget

namespace KMeansPhysicalCopies.GraphFromState
open KMeansHistory KMeansRuntime KMeansRuntime.StateWord KMeansRuntime.Branch OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

abbrev ClockData := ℚ × ℚ × ℚ
abbrev ContextData := List (List ℚ) × List ClockData
abbrev RoundArgs := ContextData × ℕ × List Bool

def clockData (c : Clock d) : ClockData := (c.τ,c.p,c.φ)
def makeRequest (d : ℕ) (a : RoundArgs) : RequestRaw :=
  let clock := a.1.2[a.2.1]?.getD (0,0,0)
  (((((1/(d:ℚ),clock.1),d),a.1.1),a.2.2.take (a.1.1.length*d)),(clock.2.1,clock.2.2),a.2.2)

@[fun_prop] theorem makeRequest_poly (d : ℕ) : Poly (makeRequest d) := by
  have cut : Poly (fun a : RoundArgs => a.2.2.take (a.1.1.length*d)) :=
    Poly.comp Poly.list_take (Poly.pair (by fun_prop) (by fun_prop))
  have clk : Poly (fun a : RoundArgs => a.1.2[a.2.1]?.getD (0,0,0)) := Poly.list_getD_comp _ (by fun_prop) (by fun_prop)
  have τ := Poly.comp (Poly.fst (α:=ℚ) (β:=ℚ × ℚ)) clk
  have pq := Poly.comp (Poly.snd (α:=ℚ) (β:=ℚ × ℚ)) clk
  have inv : Poly (fun _ : RoundArgs => 1/(d:ℚ)) := by fun_prop
  have dim : Poly (fun _ : RoundArgs => d) := by fun_prop
  exact Poly.pair
    (Poly.pair (Poly.pair (Poly.pair (Poly.pair inv τ) dim) (by fun_prop)) cut)
    (Poly.pair pq (by fun_prop))

structure ScheduledInput (d : ℕ) where
  x : PhysicalInput d
  t : ℕ
  clocks : List ClockData
  here : clocks[t]? = some (clockData x.clock)

def ScheduledInput.args (v : ScheduledInput d) : RoundArgs :=
  ((List.ofFn fun i => List.ofFn (v.x.geom.d i),v.clocks),v.t,stateWord v.x.st)

theorem ScheduledInput.request_eq (v : ScheduledInput d) : makeRequest d v.args = v.x.request.val.raw := by
  have masklen : (RationalPhysicalKernel.CopyList.view v.x.st.active).length = v.x.m*d := by
    simp only [RationalPhysicalKernel.CopyList.view,SparseGraph.ListOperation.setView,List.length_ofFn]
  have mask : (stateWord v.x.st).take (v.x.m*d) = RationalPhysicalKernel.CopyList.view v.x.st.active := by
    rw [←v.x.request_word,Request.word,←masklen]
    exact List.take_left
  unfold makeRequest ScheduledInput.args
  simp only [v.here,List.length_ofFn,Option.getD_some,mask,clockData]
  rw [←v.x.request_word]
  rfl

/-- The state and round number use the raw bit convention of the retry machine. -/
def scheduledEncoding (v : ScheduledInput d) :=
  encodePair enc (encodePair Nat.bits id) v.args

private def prepareContext (d : ℕ) : PolyProgram (scheduledEncoding (d:=d)) (fun r : Request => enc r.raw)
    (fun v => v.x.request.val) := by
  let package : PolyProgram (encodePair enc (encodePair Nat.bits id)) enc (id : RoundArgs → RoundArgs) :=
    (PolyProgram.identity enc).product ((PolyProgram.identity Nat.bits).product BooleanLists.packProgram)
  exact (package.comp (makeRequest_poly d).program).recode ScheduledInput.args (fun _ => rfl)
    (fun v => congrArg enc v.request_eq)

/-- With the restriction's matrix and finite clock table fixed in the context,
the generator accepts just the round number and evolving state word. -/
def contextGenerator (d : ℕ) (b : ℚ) (hb : 0 ≤ b) :
    PolyProgram (scheduledEncoding (d:=d)) id
      (fun v => Ticket.weightStreamWord ((v.x.physicalStep b).atoms.map (fun p => (p.1,stateWord p.2)))) := by
  exact ((prepareContext d).comp (roundProgram d b.num.toNat b.den)).congr _ (fun v => by
    change physicalRoundStream d b.num.toNat b.den (Ticket.atomsWord v.x.request.val.outerAtoms) = _
    rw [v.x.request.val.round_eq, v.x.successor_atoms b hb])

def scheduleTable (S : Schedule d h) := List.ofFn fun r : Fin S.rounds => clockData (S.clock r)

def scheduledMetric (I : MetricInput) (A : KMeansPhysicalCopies.RandomAccuracy ε) (D : I.BudgetedGrids A.plan)
    (G : Finset (Fin I.n)) (hg : KMeansPhysicalCopies.HardRestriction I.clients I.facilities I.k G)
    (r : Fin A.plan.schedule.rounds)
    (u : KMeansPhysicalCopies.State (Fin (D.count G)) (Fin I.n) (2^A.plan.exponent)) :
    ScheduledInput (2^A.plan.exponent) :=
  ⟨roundInput I A D G hg r u,r,scheduleTable A.plan.schedule,by
    simp only [scheduleTable,List.getElem?_ofFn,dite_eq_left r.isLt]; rfl⟩

#print axioms contextGenerator
#print axioms scheduledMetric
end
end KMeansPhysicalCopies.GraphFromState
