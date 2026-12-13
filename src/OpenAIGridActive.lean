import OpenAIGridStepExact
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid

abbrev BlockData := List ℚ × List ℚ × PlanCode × List ℕ

def active (v : BlockData) :=
  v.2.2.2.filter fun k => decide (0 < atRat v.2.1 k) && decide (atRat v.2.1 k < atRat v.1 k)

def pickStep (single : Bool) (v : BlockData) :=
  let ids := active v
  if decide (ids.length < (if single then 1 else 2)) then v.2.1
  else stepVector single (v.1,v.2.1,v.2.2.1,ids[0]?.getD 0,ids[1]?.getD 0)

@[fun_prop] theorem active_poly : Poly active := by
  unfold active
  apply Poly.list_filter
  · unfold atRat; fun_prop
  · fun_prop

@[fun_prop] theorem pickStep_poly (single : Bool) : Poly (pickStep single) := by
  have st := Poly.comp (stepVector_poly single) (g:=fun v : BlockData =>
    (v.1,v.2.1,v.2.2.1,(active v)[0]?.getD 0,(active v)[1]?.getD 0)) (by fun_prop)
  unfold pickStep
  apply Poly.ite <;> fun_prop (disch := assumption)

variable {α : Type} [LinearOrder α]

def blockData (E S : Finset α) (u x : Point α) (p : PlanCode) : BlockData :=
  (E.sort.map u,E.sort.map x,p,S.sort.map (fun k => E.sort.idxOf k))

theorem active_exact (E S : Finset α) (sub : S ⊆ E) (u x : Point α) (p : PlanCode) :
    active (blockData E S u x p) = (movable S u x).sort.map (fun k => E.sort.idxOf k) := by
  dsimp only [active,blockData,movable]
  rw [List.filter_map,←orderedFilter]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro k hk
  have mem := sub ((Finset.mem_sort _).mp hk)
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def,readAt E x k mem,readAt E u k mem,Bool.and_eq_true,decide_eq_true_eq]

theorem sorted_min (F : Finset α) (h : F.Nonempty) :
    F.sort = F.min' h :: (F.erase (F.min' h)).sort := by
  refine List.SortedLT.eq_of_mem_iff F.sortedLT_sort ?_ ?_
  · rw [List.sortedLT_iff_pairwise,List.pairwise_cons]
    refine ⟨?_,(F.erase _).sortedLT_sort.pairwise⟩
    intro k hk
    have H := Finset.mem_erase.mp ((Finset.mem_sort _).mp hk)
    exact lt_of_le_of_ne (F.min'_le k H.2) (Ne.symm H.1)
  · intro k
    simp only [Finset.mem_sort,List.mem_cons,Finset.mem_erase]
    by_cases hk : k=F.min' h
    · simp [hk,F.min'_mem h]
    · simp [hk]

#print axioms pickStep_poly
#print axioms active_exact
#print axioms sorted_min
end
end KMeansLP.GridEncoding
