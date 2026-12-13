import OpenAIGridOrderedPoints
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

def scatter (bs : List Bool) (ns : List ℕ) :=
  (List.range bs.length).map fun i =>
    if bs[i]?.getD false then ns[((bs.take i).filter id).length]?.getD 0 else 0

@[fun_prop] theorem scatter_poly : Poly (fun v : List Bool × List ℕ => scatter v.1 v.2) := by
  unfold scatter
  apply Poly.list_map
  · have cut : Poly (fun v : (List Bool × List ℕ) × ℕ => v.1.1.take v.2) :=
      Poly.comp Poly.list_take (g:=fun v : (List Bool × List ℕ) × ℕ => (v.1.1,v.2)) (by fun_prop)
    have rank : Poly (fun v : (List Bool × List ℕ) × ℕ => ((v.1.1.take v.2).filter id).length) := by
      apply Poly.comp Poly.list_length
      apply Poly.list_filter
      · exact Poly.snd
      · exact cut
    apply Poly.ite <;> fun_prop (disch := assumption)
  · exact Poly.comp Poly.list_indices (g:=fun v : List Bool × List ℕ => v.1) Poly.fst

theorem scatter_exact {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) (tail : List ℕ) :
    scatter (l.map p) (((l.filter p).map f)++tail) = l.map (fun a => if p a then f a else 0) := by
  induction l with
  | nil => simp [scatter]
  | cons a l ih =>
    unfold scatter at *
    rw [List.map_cons,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.map_cons]
    apply congrArg₂ List.cons
    · cases h : p a <;> simp [h]
    · rw [←ih]
      apply List.map_congr_left
      intro i _
      cases h : p a <;> simp [h,List.take_succ_cons]

def pieceMask (δ : ℚ) (z : GeometryData) :=
  (pieceList z.1).map (fun p => (ownerList δ z p).isEmpty)
@[fun_prop] theorem pieceMask_poly (δ : ℚ) : Poly (pieceMask δ) := by
  unfold pieceMask
  apply Poly.list_map
  · exact Poly.comp Poly.list_empty (ownerList_poly δ)
  · fun_prop

#print axioms scatter_exact
#print axioms scatter_poly
end
end KMeansLP.GridEncoding
