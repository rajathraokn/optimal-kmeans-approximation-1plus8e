import OpenAIGridSortedClients
import OpenAISparseSettlement
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansSpecialStar KMeansSpecialStar.BinarySettlement KMeansFrozenStageA

def rankMark (xs : List ℕ) (m : MarkCode) : SelectData :=
  if m.1 then (true,0) else
    if Poly.natMember (xs,m.2) then (false,xs.findIdx fun t => decide (t=m.2)) else (true,0)

@[fun_prop] theorem rankMark_poly : Poly (fun v : List ℕ × MarkCode => rankMark v.1 v.2) := by
  have idx : Poly (fun v : List ℕ × MarkCode => v.1.findIdx fun t => decide (t = v.2.2)) := by
    apply Poly.list_findIdx <;> fun_prop
  unfold rankMark
  apply Poly.ite
  · fun_prop
  · fun_prop
  · apply Poly.ite <;> fun_prop (disch := assumption)

def siteList {n} (D : Finset (Fin n)) := D.sort.map Fin.val

theorem siteList_mem {n} (D : Finset (Fin n)) (s : Fin n) : s.val ∈ siteList D ↔ s ∈ D := by
  simp [siteList,Fin.val_inj]

theorem rank_exact {n} (D : Finset (Fin n)) (s : Fin n) (hs : s ∈ D) :
    (siteList D).findIdx (fun t => decide (t=s.val)) = ((enum D).symm ⟨s,hs⟩).val := by
  let k := (enum D).symm ⟨s,hs⟩
  have val : (enum D k : Fin n) = s := congrArg Subtype.val ((enum D).apply_symm_apply ⟨s,hs⟩)
  rw [siteList,sortedClients,List.map_ofFn]
  apply (List.findIdx_eq (by simpa only [List.length_ofFn] using k.isLt)).mpr
  constructor
  · rw [List.getElem_ofFn]
    exact decide_eq_true (congrArg Fin.val val)
  · intro j hj
    let i : Fin D.card := ⟨j,hj.trans k.isLt⟩
    rw [List.getElem_ofFn]
    apply Bool.eq_false_iff.mpr
    intro ht
    have eq : (enum D i : Fin n) = s := Fin.ext (of_decide_eq_true ht)
    exact (ne_of_lt hj) (congrArg Fin.val ((enum D).injective (Subtype.ext (eq.trans val.symm))))

theorem rankMark_exact {n} (D : Finset (Fin n)) (s : Option (Fin n)) :
    rankMark (siteList D) (tag s) = selectorData (markChoice D s) := by
  cases s with
  | none => rfl
  | some t =>
    simp only [rankMark,tag,Bool.false_eq_true,ite_false,Poly.natMember_true,siteList_mem,markChoice]
    by_cases h : t ∈ D
    · rw [ite_eq_left h,dite_eq_left h]
      exact Prod.ext rfl (rank_exact D t h)
    · rw [ite_eq_right h,dite_eq_right h]
      rfl

#print axioms rankMark_exact
#print axioms rankMark_poly
end
end KMeansLP.GridEncoding
