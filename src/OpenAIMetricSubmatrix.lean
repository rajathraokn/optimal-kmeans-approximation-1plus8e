import OpenAIMetricAssignment
namespace KMeansLP.MetricSolver
open KMeansHistory KMeansBoxQuery QueryInput QueryBridge FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations
noncomputable section

private def followWord {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun w => g (f w)) := hf.comp hg

private def entry (w : List Bool) :=
  distW (extractPrefix (extractPrefix w)) (pairBits (discardPrefix (extractPrefix w),discardPrefix w))

private def row (w : List Bool) :=
  let ctx := extractPrefix (extractPrefix w)
  let ids := discardPrefix (extractPrefix w)
  WordList.mapWith entry (pairBits (pairBits (ctx,discardPrefix w),ids))

def distanceTable (ctx rows cols : List Bool) :=
  WordList.mapWith row (pairBits (pairBits (ctx,cols),rows))

private def entryProgram : PolyComputes entry := by
  let ctx := followWord extractPrefix_computes extractPrefix_computes
  let j := followWord extractPrefix_computes discardPrefix_computes
  let res := distW_computes ctx (j.pair discardPrefix_computes)
  exact res

private def rowProgram : PolyComputes row := by
  let ctx := followWord extractPrefix_computes extractPrefix_computes
  let cols := followWord extractPrefix_computes discardPrefix_computes
  let input := (ctx.pair discardPrefix_computes).pair cols
  let res := followWord input (WordList.mapWith_computes entryProgram)
  exact res

def distanceProgram {f a b} (hf : PolyComputes f) (ha : PolyComputes a) (hb : PolyComputes b) :
    PolyComputes (fun w => distanceTable (f w) (a w) (b w)) := by
  let res := followWord ((hf.pair hb).pair ha) (WordList.mapWith_computes rowProgram)
  exact res

def submatrix {n : ℕ} (d : Fin n → Fin n → ℚ) (A B : Finset (Fin n)) :=
  (ascending A).map (fun j : A => (ascending B).map (fun i : B => d j i))

theorem distanceTable_exact {n k Q : ℕ} {d : Fin n → Fin n → ℚ} {ctx : List Bool}
    (h : CtxOK ctx n d k Q) (A B : Finset (Fin n)) :
    distanceTable ctx (maskIndices (QueryInput.mask A)) (maskIndices (QueryInput.mask B)) =
      WordList.encode ((submatrix d A B).map RationalArray.encode) := by
  simp only [distanceTable,maskIndices_mask,WordList.mapWith_encode,submatrix,List.map_map,Function.comp_def]
  apply congrArg WordList.encode
  apply List.map_congr_left
  intro j _
  simp only [row,extractPrefix_pairBits,discardPrefix_pairBits,WordList.mapWith_encode,
    RationalArray.encode,List.map_map,Function.comp_def]
  apply congrArg WordList.encode
  apply List.map_congr_left
  intro i _
  simpa only [entry,ptW,extractPrefix_pairBits,discardPrefix_pairBits] using h.dist j i

def submatrixOf (clients : Bool) (w : List Bool) :=
  distanceTable (ctxOf w) (maskIndices (clientMaskOf w))
    (maskIndices (if clients then clientMaskOf w else facMaskOf w))

def submatrixMachine (clients : Bool) : PolyComputes (submatrixOf clients) := by
  cases clients <;> first
    | exact distanceProgram ctxOf_computes (maskIndices_computes clientMaskOf_computes)
        (maskIndices_computes facMaskOf_computes)
    | exact distanceProgram ctxOf_computes (maskIndices_computes clientMaskOf_computes)
        (maskIndices_computes clientMaskOf_computes)

theorem submatrixOf_exact (I : MetricInput) (F : Finset (Fin I.n)) (clients : Bool) :
    submatrixOf clients (restrictedInput (tableOf I) F) =
      WordList.encode ((submatrix I.d I.clients (if clients then I.clients else F)).map RationalArray.encode) := by
  let w := restrictedInput (tableOf I) F
  have ctx : CtxOK (ctxOf w) I.n I.d I.k ((tableOf I).commonDen^2) := by
    have hc := ctxOf_restricted (tableOf I) (tableOf_square I) F
    rw [distance_tableOf] at hc
    exact hc
  have cm : clientMaskOf w = QueryInput.mask I.clients := clientMaskOf_restricted (tableOf I) F
  have fm : facMaskOf w = QueryInput.mask F := facMaskOf_restricted (tableOf I) F
  change submatrixOf clients w = _
  cases clients <;> simp only [submatrixOf,cm,fm,Bool.false_eq_true,ite_false,ite_true]
  all_goals exact distanceTable_exact ctx _ _

#print axioms submatrixMachine
#print axioms submatrixOf_exact
end
end KMeansLP.MetricSolver
