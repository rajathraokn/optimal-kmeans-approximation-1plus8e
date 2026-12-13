import OpenAIGridComparisons
import OpenAIGridCloseB
import StageB
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansBundleClosing KMeansChordObjective KMeansStageB

variable {α J κ : Type} [LinearOrder α] [LinearOrder J] [DecidableEq κ]

def modelShape (F : Finset α) (m : Model α) : Prop :=
  m.base.cross = [] ∧ (∀ t ∈ m.base.linear,t.1 ∈ F) ∧ (∀ t ∈ m.terms,∀ i ∈ t.indices,i ∈ F)

theorem one_shape (F : Finset α) (g : ℚ) (q price : Point α) (p : KMeansStageB.Plan α κ) :
    modelShape F (model F g q price p) := by
  cases p with
  | near H T v L ν =>
    simp [modelShape,model,affine,Finset.mem_sort]
    exact ⟨fun _ _ _ hi _ he _ => he ▸ hi,fun _ hi _ => hi⟩
  | far G owner own need ceil =>
    by_cases h : own ∈ G <;> simp [modelShape,model,affine,h,Finset.mem_sort]
    exact fun _ _ _ hi _ he _ => he ▸ hi

theorem stage_shape (C : Finset J) (F : Finset α) (d : ℕ) (q : Point α)
    (price : J → Point α) (p : J → KMeansStageB.Plan α κ) :
    modelShape F (stageModel C F d q price p) := by
  have aux (l : List J) :
      modelShape F (combine (fun j => model F (1/(d:ℚ)) q (price j) (p j)) l) := by
    induction l with
    | nil => simp [combine,modelShape]
    | cons j l ih =>
      have h := one_shape F (1/(d:ℚ)) q (price j) (p j)
      simp only [combine,join,plus,modelShape,List.forall_mem_append,h.1,ih.1,List.nil_append]
      exact ⟨trivial,⟨h.2.1,ih.2.1⟩,h.2.2,ih.2.2⟩
  exact aux _

def modelCode (F : Finset α) (m : Model α) :=
  planCode (n:=0) F 0 (m.base.linear.map fun t => ⟨none,t⟩) (m.terms.map fun t => ⟨none,t⟩)

theorem eval_code (F : Finset α) (m : Model α) (ok : modelShape F m) (u : Point α) :
    evaluates F u (modelCode F m) (aggregate u {m.base with constant := 0} m.terms) := by
  intro y
  let l := m.base.linear.map (fun t => (⟨none,t⟩ : Marked (Fin 0) (α × ℚ)))
  let ts := m.terms.map (fun t => (⟨none,t⟩ : Marked (Fin 0) (Term α)))
  have hl : ∀ t ∈ l,t.item.1 ∈ F := by simpa only [l,List.forall_mem_map] using ok.2.1
  have ht : ∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ F := by simpa only [ts,List.forall_mem_map] using ok.2.2
  have b : markedBase 0 l = {m.base with constant := 0} := by
    simp [markedBase,l,ok.1,Function.comp_def]
  have terms : ts.map Marked.item = m.terms := by simp [ts,Function.comp_def]
  exact (score_exact F 0 l ts u y hl ht).trans (by rw [b,terms])

/-- No far-client ceiling or required-mass constant has to be evaluated for Stage B rounding. -/
theorem closeB_stage (C : Finset J) (F : Finset α) (d : ℕ) (q : Point α)
    (price : J → Point α) (p : J → KMeansStageB.Plan α κ) (ls : List (Finset α)) (sub : ∀ S ∈ ls,S ⊆ F) :
    closeB (blockList F ls,F.sort.map q,modelCode F (stageModel C F d q price p)) =
      F.sort.map (outputCounts C F d q price p ls) := by
  let m := stageModel C F d q price p
  rw [closeB_exact F ls sub q _ _ (eval_code F m (stage_shape C F d q price p) (intervalWidth q)),
    (ignore_constant (intervalWidth q) m.base m.terms).counts_eq]
  rfl

#print axioms closeB_stage
end
end KMeansLP.GridEncoding
