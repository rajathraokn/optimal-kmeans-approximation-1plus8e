import OpenAIMetricAssignment

namespace KMeansLP.MetricSolver
open KMeansHistory KMeansBoxQuery QueryInput QueryBridge FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations
open scoped BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 350000

private def indicator (w : List Bool) := BinaryRational.encode
  (if discardPrefix w = extractPrefix w then (1:ℚ) else 0)

private def indicatorMachine : PolyComputes indicator := by
  let h := (eqB_computes discardPrefix_computes extractPrefix_computes).cond
    (const_computes (BinaryRational.encode 1)) (const_computes (BinaryRational.encode 0))
  convert h using 1
  funext w
  by_cases e : discardPrefix w = extractPrefix w <;> simp [indicator,eqB,e]

/-- The input pairs a column tag with the original restricted metric query. -/
def readColumn (w : List Bool) := RationalArray.dotListsWords (pairBits
  (WordList.mapWith indicator (pairBits (extractPrefix w,colIdxOf (discardPrefix w))),
   (solveWord (discardPrefix w)).tail))

private def solverProgram : PolyComputes solveWord := queryMachine

private def indexProgram : PolyComputes colIdxOf :=
  colIdxW_computes clientMaskOf_computes facMaskOf_computes

private def follow {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun w => g (f w)) := hf.comp hg

def readColumnMachine : PolyComputes readColumn := by
  let mask := follow (extractPrefix_computes.pair (follow discardPrefix_computes indexProgram))
    (WordList.mapWith_computes indicatorMachine)
  let vectorWord := follow (follow discardPrefix_computes solverProgram) WordOperations.tail_computes
  let full := follow (mask.pair vectorWord) RationalArray.dotListsWords_computes
  exact full

private theorem selector_dot {n : ℕ} (keys : Fin n → List Bool) (tag : List Bool)
    (v : Fin n → ℚ) :
    RationalArray.dotListsWords (pairBits (WordList.mapWith indicator (pairBits
      (tag,WordList.encode (List.ofFn keys))),RationalMatrix.rowEncode v)) =
      BinaryRational.encode (∑ j, if keys j = tag then v j else 0) := by
  let u := fun j : Fin n => if keys j = tag then (1:ℚ) else 0
  have one (j : Fin n) : indicator (pairBits (tag,keys j)) = BinaryRational.encode (u j) := by
    simp only [indicator,u,extractPrefix_pairBits,discardPrefix_pairBits]
  have mask : WordList.mapWith indicator (pairBits (tag,WordList.encode (List.ofFn keys))) =
      RationalMatrix.rowEncode u := by
    rw [WordList.mapWith_ofFn,RationalMatrix.rowEncode_eq]
    exact congrArg (fun f => WordList.encode (List.ofFn f)) (funext one)
  rw [mask,RationalMatrix.dotListsWords_ofFn]
  apply congrArg BinaryRational.encode
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : keys j = tag <;> simp [h,u]

private theorem column_keys (T : Table) (F : Finset (Fin T.n)) :
    colIdxOf (restrictedInput T F) = WordList.encode (List.ofFn fun j : Fin (colList T.clients F).length =>
       scW ((colList T.clients F).get j)) := by
  rw [colIdxOf,clientMaskOf_restricted,facMaskOf_restricted,colIdxW_mask]
  let l := colList T.clients F
  have hm := List.map_ofFn (g := scW) (f := l.get)
  rw [List.ofFn_get] at hm
  exact congrArg WordList.encode hm

theorem readColumn_exact (I : MetricInput) (F : Finset (Fin I.n))
    (x : Fin (ClaudeAssignmentQuery.colList I.clients F).length → ℚ)
    (out : solveWord (restrictedInput (tableOf I) F) = true :: RationalMatrix.rowEncode x)
    (c : ClaudeAssignmentQuery.SlackCol I.clients F) :
    readColumn (pairBits (scW c,restrictedInput (tableOf I) F)) =
      BinaryRational.encode (ClaudeAssignmentQuery.columnSums I F x c) := by
  let w := restrictedInput (tableOf I) F
  let cols := ClaudeAssignmentQuery.colList I.clients F
  have idx : colIdxOf w = WordList.encode (List.ofFn fun j : Fin cols.length => scW (cols.get j)) :=
    column_keys (tableOf I) F
  change readColumn (pairBits (scW c,w)) = _
  have hx : (solveWord w).tail = RationalMatrix.rowEncode x := congrArg List.tail out
  simp only [readColumn,discardPrefix_pairBits,extractPrefix_pairBits,idx,hx]
  exact (selector_dot (fun j : Fin cols.length => scW (cols.get j)) (scW c) x).trans (by
    apply congrArg BinaryRational.encode
    rw [ClaudeAssignmentQuery.columnSums,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (ClaudeAssignmentQuery.colList I.clients F).get j = c <;>
      simp only [cols,scW_injective.eq_iff,h,ite_true,ite_false])

/-- The actual LP solution, in the column order used by its primal/dual reconstruction. -/
theorem metricColumn (I : MetricInput) (F : Finset (Fin I.n)) (hf : F.Nonempty)
    (c : ClaudeAssignmentQuery.SlackCol I.clients F) :
    readColumn (pairBits (scW c,restrictedInput (tableOf I) F)) =
      BinaryRational.encode (ClaudeAssignmentQuery.columnSums I F (vector I F) c) :=
  readColumn_exact I F (vector I F) (solveWord_spec I F hf).1 c

#print axioms metricColumn
#print axioms readColumn_exact
#print axioms readColumnMachine
end
end KMeansLP.MetricSolver
