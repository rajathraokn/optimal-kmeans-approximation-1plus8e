import OpenAIGridNearB
import OpenAIGridBlocks
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansStageB KMeansLinkedGrid

theorem farB_exact {α : Type} [LinearOrder α] {n} (F : Finset α) (o : α → Option (Fin n))
    (r : Fin n) (q price : Point α) (g : ℚ) (need ceil : (Fin n ⊕ α) → ℚ) :
    farB g (F.sort.map (fun p => decide (o p = some r)),F.sort.map price) =
      modelCode F (model F g q price
        (.far (F.image (claudeGroup o)) (claudeGroup o) (.inl r) need ceil : KMeansStageB.Plan α (Fin n ⊕ α))) := by
  let R := pieces F o (some r)
  have eq : (if Sum.inl r ∈ F.image (claudeGroup o) then
      F.filter (fun i => claudeGroup o i = Sum.inl r) else ∅) = R := by
    rw [claude_group_fiber]
    split
    · rfl
    next h =>
      symm
      unfold R
      rw [←claude_group_fiber]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact h (Finset.mem_image.mpr ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩)
  have sub : ∀ i ∈ R.sort,id i ∈ F := fun _ h => (Finset.mem_filter.mp ((Finset.mem_sort _).mp h)).1
  dsimp only [farB,modelCode,model]
  rw [eq,piece_indices]
  simp only [affine,planCode,List.map_map,Function.comp_def,List.map_nil]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  refine (priced_exact F (R.sort (· ≤ ·)) id sub g (true,0) price).trans ?_
  apply List.map_congr_left
  intro i _
  exact Prod.ext rfl (Prod.ext rfl (mul_comm _ _))

def batchPlan (xs : List PlanCode) : PlanCode := (0,xs.flatMap (fun x => x.2.1),xs.flatMap (fun x => x.2.2))

@[fun_prop] theorem batchPlan_poly : Poly batchPlan := by
  unfold batchPlan
  apply Poly.pair (by fun_prop)
  apply Poly.pair <;> apply Poly.list_flatMap <;> fun_prop

theorem batchPlan_exact {α J : Type} [LinearOrder α] (F : Finset α) (m : J → Model α) (l : List J) :
    batchPlan (l.map (fun j => modelCode F (m j))) = modelCode F (combine m l) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [batchPlan,modelCode,planCode,combine,join,KMeansChordObjective.plus,List.map_cons,
      List.flatMap_cons,List.map_append] at *
    exact Prod.ext rfl (Prod.ext (congrArg (_ ++ ·) (congrArg (fun a : PlanCode => a.2.1) ih))
      (congrArg (_ ++ ·) (congrArg (fun a : PlanCode => a.2.2) ih)))

#print axioms farB_exact
#print axioms batchPlan_exact
end
end KMeansLP.GridEncoding
