import OpenAIPolynomialSeed
import ClaudeFinishBridge
import ClaudeSamplerFrame
namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansLP KMeansBudget KMeansRuntime Sampler Hard Format Finish GraphFromState
open scoped Classical
noncomputable section

private theorem collect_codes {G X C B : Type} (f : G → List Bool → Option X)
    (g : G → C) (a : X → B) (fw : C → List Bool → Option B)
    (agree : ∀ k s, fw (g k) s = (f k s).map a) :
    ∀ ks ss, collectWith fw (ks.map g) ss =
      (collectWith f ks ss).map (List.map (fun p => (g p.1,a p.2)))
  | [],_ => rfl
  | _::_,[] => rfl
  | k::ks,s::ss => by
    simp only [List.map_cons,collectWith,agree]
    cases h : f k s with
    | none => rfl
    | some x =>
      simp only [Option.map_some,collect_codes f g a fw agree ks ss,Option.map_map]
      rfl

private theorem segment_mask (I : MetricInput) (A : RandomAccuracy ε) (D : I.BudgetedGrids A.plan)
    (G : Finset (Fin I.n)) (fuel W : ℕ) (s : List Bool) :
    ((segment I A D G fuel W s).map (readMask I.n)).map mask = segment I A D G fuel W s := by
  unfold segment
  split
  · unfold hardSegment
    simp only [Option.map_map,Function.comp_def,readMask_mask]
  · simp only [Option.map_some,readMask_mask]

/-- Word-level finishing uses the previously implemented finishing machine:
each query is the metric word paired with its restriction mask. -/
def machineOutput (A : RandomAccuracy ε) (K : ℕ) (I : MetricInput) (bits : List Bool) :=
  let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
  let W := (blockPolynomial A).eval I.encode.length
  let Q := queryList I.d I.facilities A.depth
  let fuel := K*Q.length
  let M := fuel*(A.plan.schedule.rounds*W)
  (collectWith (fun w => segment I A D (readMask I.n (restWord w)) fuel W)
    (Q.map (queryCode I)) (chunkRows M Q.length bits)).map
    (finishOf A.depth (A.plan.schedule.allowance A.plan.error))

theorem machineOutput_eq (A : RandomAccuracy ε) (K : ℕ) (I : MetricInput) (bits : List Bool) :
    machineOutput A K I bits = seededOutput A K I bits := by
  let Q := queryList I.d I.facilities A.depth
  let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
  let W := (blockPolynomial A).eval I.encode.length
  let fuel := K*Q.length
  let ss := chunkRows (fuel*(A.plan.schedule.rounds*W)) Q.length bits
  let draw := fun g s => (segment I A D g fuel W s).map (readMask I.n)
  let first := fun w => segment I A D (readMask I.n (restWord w)) fuel W
  let second := fun w => segment I A D (readMask I.n w) fuel W
  have one (g s) : first (queryCode I g) s = (draw g s).map mask := by
    simp only [first,queryCode,restWord_pairWord,Finish.qmask_eq,readMask_mask,draw,segment_mask]
  have two (g s) : second (mask g) s = (draw g s).map mask := by simp only [second,readMask_mask,draw,segment_mask]
  change (collectWith first (Q.map (queryCode I)) ss).map _ = (collectWith second (Q.map mask) ss).map _
  rw [collect_codes draw (queryCode I) mask first one,collect_codes draw mask mask second two]
  cases h : collectWith draw Q ss with
  | none => rfl
  | some answers =>
    have hn := collectWith_ne_nil draw h (queryList_ne_nil I.d I.facilities A.depth)
    simp only [Option.map_some]
    rw [finish_frame A I answers hn]
    simp [finishMasks,List.map_map,Function.comp_def,readMask_mask]

#print axioms machineOutput_eq
end
end KMeansPhysicalCopies.GeneratedHistory
