import OpenAIGridTicketStep
import OpenAIGridAcceptance
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansRuntime KMeansRuntime.Hard KMeansRuntime.StateWord KMeansRuntime.Centers KMeansBudget
open KMeansPhysicalCopies.GeneratedHistory KMeansPhysicalCopies.MachineInterop KMeansPhysicalCopies.GraphFromState
open KMeansLP.FieldMachines KMeansLP.MetricSolver KMeansLP.QueryBridge KMeansBoxQuery
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations

variable {ε : ℝ} (A : RandomAccuracy ε) (I : MetricInput) (G : Finset (Fin I.n))
    (hg : HardRestriction I.clients I.facilities I.k G)

def betweenSites (v : List ℕ × Distances) :=
  v.1.map fun i => v.1.map fun j => atPair v.2 i j

@[fun_prop] theorem betweenSites_poly : Poly betweenSites := by
  unfold betweenSites
  apply Poly.list_map
  · apply Poly.list_map
    · unfold atPair atRat; fun_prop
    · fun_prop
  · fun_prop

theorem betweenSites_eq {m n d} (U : PreparedRun (Fin m) (Fin n) d) (D : Fin n → Fin n → ℚ) :
    betweenSites (siteListOf U,distRows D) = distRows (fun i j => D (U.site i) (U.site j)) := by
  simp [betweenSites,siteListOf,distRows,List.map_ofFn,Function.comp_def,atPair,atRat]

def betweenWord (w : List Bool) :=
  readThen betweenSites (pairBits (numberedSites A.plan w,distWord w))
def betweenMachine : PolyComputes (betweenWord A) :=
  ((numberedSitesMachine A.plan).pair distWordMachine).comp (readThenMachine betweenSites_poly)

theorem betweenWord_eq :
    letI : MetricSpace (Fin I.n) := I.space
    let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
    let U := (D.build G hg).run
    betweenWord A (queryCode I G) = enc (distRows (fun i j => I.d (U.site i) (U.site j))) := by
  dsimp only
  rw [betweenWord,numberedSites_exact A.plan I G hg,distQuery I G hg,pair_enc,readThen_eq,betweenSites_eq]

#print axioms betweenWord_eq

end
end KMeansLP.GridEncoding

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansRuntime KMeansRuntime.Hard KMeansRuntime.StateWord KMeansRuntime.Centers KMeansBudget
open KMeansPhysicalCopies.GeneratedHistory KMeansPhysicalCopies.MachineInterop KMeansPhysicalCopies.GraphFromState
open KMeansLP.FieldMachines KMeansLP.MetricSolver KMeansLP.QueryBridge KMeansBoxQuery
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations

variable {ε : ℝ} (A : RandomAccuracy ε)

def contextOf (w : List Bool) :=
  pairBits (betweenWord A w,pairBits (firstState A.plan w,
    pairBits (coreWord A.plan w,acceptWord A w)))
def contextMachine : PolyComputes (contextOf A) :=
  (betweenMachine A).pair ((firstStateMachine A.plan).pair
    ((coreWordMachine A.plan).pair (acceptWordMachine A)))

def stepArg (w : List Bool) := pairBits (extractPrefix (extractPrefix w),discardPrefix w)
def endArg (w : List Bool) := pairBits (discardPrefix (discardPrefix (extractPrefix w)),discardPrefix w)

def stepArgMachine : PolyComputes stepArg := (extractPrefix_computes.comp extractPrefix_computes).pair discardPrefix_computes
def endArgMachine : PolyComputes endArg :=
  ((extractPrefix_computes.comp discardPrefix_computes).comp discardPrefix_computes).pair discardPrefix_computes

def evaluators : GridEvaluators :=
  let S := A.plan.schedule
  let b := S.threshold A.plan.error
  { context := contextOf A
    start := extractPrefix ∘ discardPrefix
    table := ticketStep S.clock S.rounds b.num.toNat b.den ∘ stepArg
    pass := passFullB ∘ endArg
    centers := centersFullM ∘ endArg
    contextMachine := contextMachine A
    startMachine := discardPrefix_computes.comp extractPrefix_computes
    tableMachine := stepArgMachine.comp (ticketMachine S.clock S.rounds b.num.toNat b.den)
    passMachine := endArgMachine.comp passFullB_computes
    centersMachine := endArgMachine.comp centersFullM_computes }

#print axioms evaluators

end
end KMeansLP.GridEncoding

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansRuntime KMeansRuntime.Hard KMeansRuntime.StateWord KMeansRuntime.Centers KMeansBudget
open KMeansPhysicalCopies.GeneratedHistory KMeansPhysicalCopies.MachineInterop KMeansPhysicalCopies.GraphFromState
open KMeansLP.FieldMachines KMeansLP.MetricSolver KMeansLP.QueryBridge KMeansBoxQuery
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations

variable {ε : ℝ} (A : RandomAccuracy ε) (I : MetricInput) (G : Finset (Fin I.n))
    (hg : HardRestriction I.clients I.facilities I.k G)

theorem tableStep_exact (t : ℕ) (ht : t < A.plan.schedule.rounds) :
    let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
    let S := A.plan.schedule
    let b := S.threshold A.plan.error
    ∀ u : KMeansPhysicalCopies.State (Fin (D.count G)) (Fin I.n) (2^A.plan.exponent),
      ticketStep S.clock S.rounds b.num.toNat b.den
        (pairBits (betweenWord A (queryCode I G),pairBits (t.bits,stateWord u))) =
        Sampler.tableWord (generatedRows I A D G hg t (stateWord u)) := by
  intro D S b u
  let x := roundInput I A D G hg t u
  have e : betweenWord A (queryCode I G) = enc (distRows x.geom.d) := betweenWord_eq A I G hg
  rw [e,generatedRows,decodeState_word]
  exact ticketStep_eq S.clock S.rounds b.num.toNat b.den x t ht rfl

theorem endArg_eq (w : List Bool) :
    letI : MetricSpace (Fin I.n) := I.space
    let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
    let U := (D.build G hg).run
    let p := passCtxOf G U.clients I.d (I.k + A.plan.schedule.allowance A.plan.error)
      (A.threshold * dualBound I A D G hg)
    endArg (pairBits (contextOf A (queryCode I G),w)) = pairBits (fullCtxWord (Centers.ctxOf U I.d) p,w) := by
  let _ : MetricSpace (Fin I.n) := I.space
  intro D U p
  simp only [endArg,contextOf,extractPrefix_pairBits,discardPrefix_pairBits]
  rw [coreWord_eq A.plan I G hg,acceptWord_eq A I G hg]
  have h : U.clients = I.clients := (D.build G hg).clients
  unfold fullCtxWord p
  rw [h]

theorem evaluators_agree : (evaluators A).Agrees A := by
  intro I
  let _ : MetricSpace (Fin I.n) := I.space
  intro D G _ hg c P
  let U := (D.build G hg).run
  have len : (Centers.ctxOf U I.d).clients.length = (Centers.ctxOf U I.d).n := List.length_ofFn
  dsimp only [c,evaluators,Function.comp_apply]
  refine ⟨?_,?_,?_,?_⟩
  · rw [contextOf,discardPrefix_pairBits,extractPrefix_pairBits]
    exact firstState_exact A.plan I G hg
  · intro t ht u
    simp only [stepArg,contextOf,extractPrefix_pairBits,discardPrefix_pairBits]
    exact tableStep_exact A I G hg t ht u
  · intro u
    rw [endArg_eq A I G hg,passFullB_ctx _ _ _ len,centersWord_stateWord]
    exact passWord_plan P I.d U.clients G I.k (A.plan.schedule.allowance A.plan.error)
      A.threshold (dualBound I A D G hg) u
  · intro u
    rw [endArg_eq A I G hg,centersFullM_ctx _ _ _ len]
    exact centersWord_stateWord U I.d u

#print axioms evaluators_agree

end
end KMeansLP.GridEncoding

namespace KMeansHistory
open KMeansLP.GridEncoding KMeansPhysicalCopies.GeneratedHistory

/-- For every positive accuracy, a finite-alphabet polynomial bit-time randomized
    machine returns exactly k eligible centers within 1 + 8/e + ε with probability
    at least two thirds. Every other outcome is an explicit timeout. -/
theorem randomized_metric_kmeans : RandomizedMetricKMeansTarget :=
  target_of_grid_evaluators (fun _ _ A => ⟨evaluators A,evaluators_agree A⟩)

#print axioms randomized_metric_kmeans
end KMeansHistory

