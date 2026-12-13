import OpenAIGridBlockRun
import OpenAIGridStageInputs
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective KMeansGridPrecision

def signedIds (test : ℚ → Bool) (rows : List StartRow) :=
  selectedIndices (rows.map (fun r => test r.2.1))

theorem signedIds_poly (test : ℚ → Bool) (ht : Poly test) : Poly (signedIds test) := by
  apply Poly.comp selectedIndices_poly (g:=fun rows : List StartRow => rows.map (fun r => test r.2.1))
  apply Poly.list_map
  · exact Poly.comp ht (g:=fun v : List StartRow × StartRow => v.2.2.1) (by fun_prop)
  · fun_prop

theorem signedIds_exact {α : Type} [LinearOrder α] (E : Finset α) (rows : α → StartRow)
    (test : ℚ → Prop) [DecidablePred test] :
    signedIds (fun q => decide (test q)) (E.sort.map rows) =
      (E.filter (fun i => test (rows i).2.1)).sort.map (fun i => E.sort.idxOf i) := by
  rw [signedIds,List.map_map,selectedIndices_exact _ (Finset.sort_nodup _ _),←orderedFilter]
  rfl

abbrev StageCode := List StartRow × PlanCode

def roundStage (v : StageCode) :=
  let u := v.1.map (fun r => r.2.2.1)
  let x := v.1.map (fun r => r.2.2.2)
  let a := blockClose (u,x,v.2,signedIds (fun s => decide (0<s)) v.1)
  let b := blockClose (u,a,v.2,signedIds (fun s => decide (s=0)) v.1)
  blockOpen (u,b,v.2,signedIds (fun s => decide (s<0)) v.1)

@[fun_prop] theorem roundStage_poly : Poly roundStage := by
  have P := Poly.comp (signedIds_poly (fun s => decide (0<s)) (by fun_prop)) (g:=fun v : StageCode => v.1) Poly.fst
  have F := Poly.comp (signedIds_poly (fun s => decide (s=0)) (by fun_prop)) (g:=fun v : StageCode => v.1) Poly.fst
  have N := Poly.comp (signedIds_poly (fun s => decide (s<0)) (by fun_prop)) (g:=fun v : StageCode => v.1) Poly.fst
  have u : Poly (fun v : StageCode => v.1.map (fun r => r.2.2.1)) := by apply Poly.list_map <;> fun_prop
  have x : Poly (fun v : StageCode => v.1.map (fun r => r.2.2.2)) := by apply Poly.list_map <;> fun_prop
  have a := Poly.comp blockClose_poly (Poly.pair u (Poly.pair x (Poly.pair Poly.snd P)))
  have b := Poly.comp blockClose_poly (Poly.pair u (Poly.pair a (Poly.pair Poly.snd F)))
  have c := Poly.comp blockOpen_poly (Poly.pair u (Poly.pair b (Poly.pair Poly.snd N)))
  exact c

theorem roundStage_exact {α : Type} [LinearOrder α] (E : Finset α) (s u x : Point α)
    (p : PlanCode) (P : Quadratic α) (ok : evaluates E u p P) (q : Point α) :
    roundStage (E.sort.map (fun i => (q i,s i,u i,x i)),p) =
      E.sort.map (rounded P (plusSet E s) (freeSet E s) (minusSet E s) u x) := by
  let rows := fun i => (q i,s i,u i,x i)
  have pos := signedIds_exact E rows (fun z => 0<z)
  have free := signedIds_exact E rows (fun z => z=0)
  have neg := signedIds_exact E rows (fun z => z<0)
  dsimp only [roundStage]
  rw [pos,free,neg,List.map_map,List.map_map]
  let a := closeBlock P (plusSet E s) u x
  let b := closeBlock P (freeSet E s) u a
  have h₁ := blockClose_exact E (plusSet E s) (Finset.filter_subset _ _) u x p P ok
  have h₂ := blockClose_exact E (freeSet E s) (Finset.filter_subset _ _) u a p P ok
  have h₃ := blockOpen_exact E (minusSet E s) (Finset.filter_subset _ _) u b p P ok
  unfold blockData at h₁ h₂ h₃
  dsimp only [rows,Function.comp_def]
  erw [h₁,h₂]
  exact h₃

#print axioms roundStage_poly
#print axioms roundStage_exact
end
end KMeansLP.GridEncoding
