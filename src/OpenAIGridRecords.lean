import OpenAIGridEmit
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective KMeansSpecialStar
open KMeansFrozenStageA

variable {α : Type} [LinearOrder α] {n : ℕ}

def records (E : Finset α) (S : Finset (Fin n)) (D : α → Finset (Fin n)) (q s y : Point α) (p : PlanCode) : Snapshot :=
  let box := width (weight s) q
  (E.sort.map q,E.sort.map (weight s),E.sort.map box,E.sort.map y,p,
    (movable (minusSet E s) box y).sort.map (fun k => E.sort.idxOf k),groupsOf E S D)

def tableCode (E : Finset α) (D : α → Finset (Fin n)) (a : Counts α (Fin n)) :=
  E.sort.map (rowAt D a)

theorem snapshot_exact (E : Finset α) (S : Finset (Fin n)) (D : α → Finset (Fin n))
    (q s : Point α) (J : RawObjective α (Fin n)) (ok : supported E J) :
    let β := weight s
    let box := width β q
    let x := KMeansStageA.start β q
    let c := J.offset q
    let l := J.slopes β
    let ts := J.terms β q
    let y := normalizedPlan E s q (markedBase c l) (ts.map Marked.item)
    let p := planCode E c l ts
    snapshot (groupsOf E S D) (E.sort.map (fun i => (q i,s i,box i,x i)),p) =
      records E S D q s y p := by
  let β := weight s
  let box := width β q
  let x := KMeansStageA.start β q
  let p := planCode E (J.offset q) (J.slopes β) (J.terms β q)
  let y := normalizedPlan E s q (markedBase (J.offset q) (J.slopes β)) ((J.terms β q).map Marked.item)
  dsimp only [snapshot]
  rw [normalized_exact E J s q ok,signedIds_exact E (fun i => (q i,s i,box i,x i)) (fun z => z<0)]
  simp only [records,scales,List.map_map,Function.comp_def,decide_eq_true_eq]
  have h := active_exact E (minusSet E s) (Finset.filter_subset _ _) box y p
  unfold blockData at h
  erw [h]
  rfl

theorem siteList_empty (D : Finset (Fin n)) :
    (siteList D).isEmpty = true ↔ ¬D.Nonempty := by
  rw [List.isEmpty_iff,←List.length_eq_zero_iff]
  simp [siteList,Finset.not_nonempty_iff_eq_empty]

theorem record_at (E : Finset α) (S : Finset (Fin n)) (D : α → Finset (Fin n))
    (q s y : Point α) (p : PlanCode) (i : α) (hi : i ∈ E) (sub : D i ⊆ S) :
    let box := width (weight s) q
    let ids := siteList (D i)
    let pending := (movable (minusSet E s) box y).sort.map (fun k => E.sort.idxOf k)
    let ξ := y i / weight s i
    emitRow (records E S D q s y p) (E.sort.idxOf i) =
      if (!pending.isEmpty && decide (E.sort.idxOf i = pending[0]?.getD 0) && !ids.isEmpty) then
        cyclicRow ids (q i) ξ (windowChoice (ids,ξ,(E.sort.idxOf i,box i,E.sort.map y),p))
      else plainRow ids (q i) (y i) := by
  dsimp only [emitRow,records]
  have col := column_exact E S D i hi sub
  unfold position at col
  rw [col,readAt E q i hi,readAt E y i hi,readAt E (weight s) i hi,readAt E _ i hi]

#print axioms snapshot_exact
#print axioms record_at
end
end KMeansLP.GridEncoding
