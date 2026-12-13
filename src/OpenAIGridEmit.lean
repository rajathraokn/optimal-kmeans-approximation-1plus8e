import OpenAIGridWindow
import OpenAIGridColumns
import OpenAIGridCountRows
import OpenAIGridNormalized
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective KMeansSpecialStar
open KMeansFrozenStageA

abbrev Snapshot := List ℚ × List ℚ × List ℚ × List ℚ × PlanCode × List ℕ × Groups

def emitRow (v : Snapshot) (k : ℕ) :=
  let ids := column v.2.2.2.2.2.2 k
  let pending := v.2.2.2.2.2.1
  let q := atRat v.1 k
  let y := atRat v.2.2.2.1 k
  if (!pending.isEmpty && decide (k = pending[0]?.getD 0) && !ids.isEmpty) then
    let ξ := y / atRat v.2.1 k
    cyclicRow ids q ξ (windowChoice (ids,ξ,(k,atRat v.2.2.1 k,v.2.2.2.1),v.2.2.2.2.1))
  else plainRow ids q y

def emitRows (v : Snapshot) := (List.range v.2.2.2.1.length).map (emitRow v)

@[fun_prop] theorem emitRow_poly : Poly (fun v : Snapshot × ℕ => emitRow v.1 v.2) := by
  let ids := fun v : Snapshot × ℕ => column v.1.2.2.2.2.2.2 v.2
  let ξ := fun v : Snapshot × ℕ => atRat v.1.2.2.2.1 v.2 / atRat v.1.2.1 v.2
  have hc : Poly ids := Poly.comp column_poly (g:=fun v : Snapshot × ℕ => (v.1.2.2.2.2.2.2,v.2)) (by fun_prop)
  have hx : Poly ξ := by unfold ξ atRat; fun_prop
  have win := Poly.comp windowChoice_poly (g:=fun v : Snapshot × ℕ =>
    (ids v,ξ v,(v.2,atRat v.1.2.2.1 v.2,v.1.2.2.2.1),v.1.2.2.2.2.1)) (by
      unfold atRat; fun_prop (disch := assumption))
  have hq : Poly (fun v : Snapshot × ℕ => atRat v.1.1 v.2) := by unfold atRat; fun_prop
  have hy : Poly (fun v : Snapshot × ℕ => atRat v.1.2.2.2.1 v.2) := by unfold atRat; fun_prop
  have cy := Poly.comp cyclicRow_poly (Poly.pair hc (Poly.pair hq (Poly.pair hx win)))
  have pl := Poly.comp plainRow_poly (Poly.pair hc (Poly.pair hq hy))
  have test : Poly (fun v : Snapshot × ℕ => !v.1.2.2.2.2.2.1.isEmpty &&
      decide (v.2 = v.1.2.2.2.2.2.1[0]?.getD 0) && !(ids v).isEmpty) := by
    fun_prop (disch := assumption)
  exact Poly.ite test cy pl

@[fun_prop] theorem emitRows_poly : Poly emitRows := by
  unfold emitRows
  apply Poly.list_map
  · exact emitRow_poly
  · exact Poly.comp Poly.list_indices (g:=fun v : Snapshot => v.2.2.2.1) (by fun_prop)

def snapshot (gs : Groups) (v : StageCode) : Snapshot :=
  let box := v.1.map (fun r => r.2.2.1)
  let y := roundStage v
  let neg := signedIds (fun s => decide (s<0)) v.1
  (v.1.map Prod.fst,(scales v.1).2,box,y,v.2,active (box,y,v.2,neg),gs)

@[fun_prop] theorem snapshot_poly : Poly (fun v : Groups × StageCode => snapshot v.1 v.2) := by
  have N := Poly.comp (signedIds_poly (fun s => decide (s<0)) (by fun_prop))
    (g:=fun v : Groups × StageCode => v.2.1) (by fun_prop)
  have Q : Poly (fun v : Groups × StageCode => v.2.1.map Prod.fst) := by apply Poly.list_map <;> fun_prop
  have B : Poly (fun v : Groups × StageCode => v.2.1.map (fun r => r.2.2.1)) := by apply Poly.list_map <;> fun_prop
  have Y := Poly.comp roundStage_poly (g:=fun v : Groups × StageCode => v.2) Poly.snd
  have P : Poly (fun v : Groups × StageCode => v.2.2) := by fun_prop
  have W : Poly (fun v : Groups × StageCode => (scales v.2.1).2) := by fun_prop
  have A := Poly.comp active_poly (Poly.pair B (Poly.pair Y (Poly.pair P N)))
  have out := Poly.pair Q (Poly.pair W (Poly.pair B (Poly.pair Y (Poly.pair P (Poly.pair A Poly.fst)))))
  exact out

#print axioms emitRows_poly
#print axioms snapshot_poly
end
end KMeansLP.GridEncoding
