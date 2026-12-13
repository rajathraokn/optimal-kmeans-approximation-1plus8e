import OpenAIHardRestrictionMachine
import OpenAIHardTrialDimensions

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansLP KMeansBudget KMeansRuntime Sampler Hard Format Finish GraphFromState StateWord
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations
open scoped Classical
noncomputable section

/-- Grid initialization and the three operations on a prepared grid. All read and write binary words. -/
structure GridEvaluators where
  context : List Bool → List Bool
  start : List Bool → List Bool
  table : List Bool → List Bool
  pass : List Bool → Bool
  centers : List Bool → List Bool
  contextMachine : PolyComputes context
  startMachine : PolyComputes start
  tableMachine : PolyComputes table
  passMachine : PolyComputes (fun w => [pass w])
  centersMachine : PolyComputes centers

def GridEvaluators.prep (g : GridEvaluators) (A : RandomAccuracy ε) (w : List Bool) :=
  let e := extractPrefix w
  let c := g.context (discardPrefix w)
  let a := g.start c
  pairBits (pairBits (capWord A e,pairBits (pathShape A e,pairBits (pairBits (a,c),a))),c)

def GridEvaluators.prepMachine (g : GridEvaluators) (A : RandomAccuracy ε) :
    PolyComputes (g.prep A) := by
  let c := discardPrefix_computes.comp g.contextMachine
  let a := c.comp g.startMachine
  let cap := extractPrefix_computes.comp (capWordMachine A)
  let shape := extractPrefix_computes.comp (pathShapeMachine A)
  exact (cap.pair (shape.pair ((a.pair c).pair a))).pair c

private def guardTable (R : ℕ) (f : List Bool → List Bool) (x : List Bool) :=
  if value (extractPrefix (discardPrefix x)) < R then f x else tableWord []

private def guardMachine (R : ℕ) {f} (hf : PolyComputes f) : PolyComputes (guardTable R f) := by
  let t := discardPrefix_computes.comp extractPrefix_computes
  have cmp := NatOps.lt t (const_computes R.bits)
  have m := cmp.cond hf (const_computes (tableWord []))
  convert m using 1
  funext w
  simp only [guardTable,Function.comp_def,value_bits,decide_eq_true_eq]

/-- Every check here concerns a legal state and an executed round. -/
def GridEvaluators.Agrees (g : GridEvaluators) (A : RandomAccuracy ε) : Prop :=
  ∀ (I : MetricInput),
    letI : MetricSpace (Fin I.n) := I.space
    let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
    ∀ G ∈ queryList I.d I.facilities A.depth, ∀ h : HardRestriction I.clients I.facilities I.k G,
      let c := g.context (queryCode I G)
      let P := generatedPlan I A D G h
      g.start c = stateWord P.startState ∧
        (∀ t < A.plan.schedule.rounds, ∀ u : State (Fin (D.count G)) (Fin I.n) (2^A.plan.exponent), g.table (pairBits (c,pairBits (t.bits,stateWord u))) =
          tableWord (generatedRows I A D G h t (stateWord u))) ∧
        (∀ u, g.pass (pairBits (c,stateWord u)) =
          trialPass P I.d (D.build G h).run.clients G I.k (A.plan.schedule.allowance A.plan.error)
            A.threshold (dualBound I A D G h) u) ∧
        (∀ u, g.centers (pairBits (c,stateWord u)) = mask (P.centers u))

private theorem retry_valid {row : ℕ → List Bool → List (ℕ × List Bool)} {a : List Bool}
    (valid : List Bool → Prop) (ha : valid a) (closed : ∀ t v, valid v → ∀ p ∈ row t v, valid p.2)
    (test test' : List Bool → Bool) (out out' : List Bool → List Bool)
    (ht : ∀ v, valid v → test v = test' v) (ho : ∀ v, valid v → out v = out' v) :
    ∀ tries, (retryPaths row a a test tries).map out = (retryPaths row a a test' tries).map out'
  | [] => rfl
  | rs::rss => by
    have ok := pathWord_closed valid ha ha closed rs
    simp only [retryPaths,ht _ ok]
    split
    · exact congrArg some (ho _ ok)
    · exact retry_valid valid ha closed test test' out out' ht ho rss

def GridEvaluators.query (g : GridEvaluators) (A : RandomAccuracy ε) (K : ℕ) :=
  planQuery (guardTable A.plan.schedule.rounds g.table) g.centers g.pass (g.prep A) (attemptShape A K)

def GridEvaluators.queryMachine (g : GridEvaluators) (A : RandomAccuracy ε) (K : ℕ) :
    PolyComputes (g.query A K) :=
  planQuery_computes (guardMachine _ g.tableMachine) g.centersMachine g.passMachine
    (g.prepMachine A) (attemptShapeMachine A K)

theorem GridEvaluators.query_exact (g : GridEvaluators) (A : RandomAccuracy ε) (ok : g.Agrees A) (K : ℕ) :
    HardQueryAgreement A K (g.query A K) := by
  intro I Q W D G mem hg s
  let : MetricSpace (Fin I.n) := I.space
  let P := generatedPlan I A D G hg
  let a := stateWord P.startState
  let c := g.context (queryCode I G)
  let R := A.plan.schedule.rounds
  let R0 := generatedRows I A D G hg
  let rows := fun t v => if t < R then R0 t v else []
  let valid := fun v => ∃ u : State (Fin (D.count G)) (Fin I.n) (2^A.plan.exponent), stateWord u = v
  obtain ⟨start,table,pass,cent⟩ := ok I G mem hg
  have ha : valid a := ⟨P.startState,rfl⟩
  have closed (t v) (hv : valid v) (p) (hp : p ∈ rows t v) : valid p.2 := by
    obtain ⟨u,rfl⟩ := hv
    by_cases hr : t<R
    · change p ∈ (if t<R then R0 t (stateWord u) else []) at hp
      rw [ite_eq_left hr,show R0 t (stateWord u) = _ from generatedRows_spec I A D G hg t u] at hp
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨z.2,rfl⟩
    · simp [rows,hr] at hp
  have tbl (t v) (hv : valid v) : guardTable R g.table (pairBits (c,pairBits (t.bits,v))) = tableWord (rows t v) := by
    obtain ⟨u,rfl⟩ := hv
    simp only [guardTable,discardPrefix_pairBits,extractPrefix_pairBits,value_bits,rows]
    by_cases hr : t<R
    · simpa only [ite_eq_left hr] using table t hr u
    · simp only [ite_eq_right hr]
  let B := stateWordBound (2^A.plan.exponent) I.encode.length
  have bound (v) (hv : valid v) : v.length ≤ B := by
    obtain ⟨u,rfl⟩ := hv
    exact stateWord_le I A D G u
  have prep : g.prep A (pairBits (I.encode,queryCode I G)) =
      pairBits (pairBits (capWord A I.encode,pairBits (BinarySeed.shape [R,W],pairBits (pairBits (a,c),a))),c) := by
    simp only [GridEvaluators.prep,extractPrefix_pairBits,discardPrefix_pairBits,start,pathShape_exact]
    rfl
  have run := planQuery_pack (rowsOf:=rows) (centersM:=g.centers) (passB:=g.pass) valid a a ha ha closed tbl
    (fun _ => rfl) (fun _ => rfl) B bound (capWord A I.encode) R W (K*Q.length)
    (le_of_eq (capWord_length A I.encode).symm) I.encode (queryCode I G) prep (attemptShape_exact I A K _) s
  rw [GridEvaluators.query,run]
  apply congrArg encodeOutcome
  let test := fun w => trialPass P I.d (D.build G hg).run.clients G I.k (A.plan.schedule.allowance A.plan.error)
    A.threshold (dualBound I A D G hg) (decodeState P.startState w)
  let out := fun w => mask (P.centers (decodeState P.startState w))
  have te v (hv : valid v) : g.pass (pairBits (c,v)) = test v := by
    obtain ⟨u,rfl⟩ := hv
    simpa only [test,decodeState_word] using pass u
  have ou v (hv : valid v) : g.centers (pairBits (c,v)) = out v := by
    obtain ⟨u,rfl⟩ := hv
    simpa only [out,decodeState_word] using cent u
  rw [retry_valid valid ha closed _ test _ out te ou]
  have same := retryPaths_congr rows R0 a a test R (fun t ht => by funext v; simp [rows,ht]) _
    (attemptRows_length_le W R (K*Q.length) s)
  rw [same]
  rfl

theorem target_of_grid_evaluators
    (impl : ∀ (ε : ℝ), 0 < ε → ∀ A : RandomAccuracy ε, ∃ g : GridEvaluators, g.Agrees A) :
    RandomizedMetricKMeansTarget := by
  apply target_of_hard_query_machine
  intro ε hp A K
  obtain ⟨g,agree⟩ := impl ε hp A
  exact ⟨_,⟨g.queryMachine A K⟩,g.query_exact A agree K⟩

#print axioms target_of_grid_evaluators
end
end KMeansPhysicalCopies.GeneratedHistory
