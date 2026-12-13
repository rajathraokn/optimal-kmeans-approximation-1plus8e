import OpenAIGridScatter
import OpenAIGridOffTargets
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansGridPrecision KMeansClipHandoff

theorem pieceMask_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) :
    let B := x.setup h M δ
    pieceMask δ (encodedGeometry x h M) = B.facilities.sort.map (fun p => decide (B.owner p = none)) := by
  dsimp only
  change (pieceList (x.view h)).map _ = _
  rw [←pack_ord,←ordered_labels x h M δ,List.map_map,List.map_map]
  apply List.map_congr_left
  intro p hp
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply,Function.comp_apply,decide_eq_true_eq]
  exact free_exact x h M δ hδ p hp

theorem direct_scatter {ι : Type} [LinearOrder ι] {n} (F : Finset ι) (S : Finset (Fin n)) (o : ι → Option (Fin n))
    (D : Id ι (Fin n) → Finset (Fin n)) (a : Counts (Id ι (Fin n)) (Fin n)) :
    scatter (F.sort.map (fun p => decide (o p = none)))
        ((tableCode (coordinates F S o) D a).map Prod.fst) =
      F.sort.map (fun p => if o p = none then a.opening (.direct p) else 0) := by
  simp only [tableCode,sorted_coordinates,List.map_append,List.map_map,Function.comp_def,rowAt]
  have hw := scatter_exact F.sort (fun p => decide (o p=none)) (fun p => a.opening (.direct p))
  rw [orderedFilter] at hw
  simp only [decide_eq_true_eq] at hw
  exact hw _

def transfer {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (z : GeometryData) :=
  let a := stageCounts P z
  handoffRows Δ P.δ ((z,activationRows z a),scatter (pieceMask P.δ z) (a.map Prod.fst))

set_option maxHeartbeats 800000 in
theorem transfer_poly {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) : Poly (transfer P) := by
  have t := stageCounts_poly P
  have op : Poly (fun z : GeometryData => (stageCounts P z).map Prod.fst) := by
    apply Poly.list_map
    · fun_prop
    · exact t
  have got := Poly.comp activationRows_poly (Poly.pair Poly.identity t)
  have opens := Poly.comp scatter_poly (Poly.pair (pieceMask_poly P.δ) op)
  have machine := Poly.comp (handoffRows_poly Δ P.δ) (Poly.pair (Poly.pair Poly.identity got) opens)
  unfold transfer
  exact machine

theorem transfer_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    let B := x.setup h P.M P.δ
    let E := coordinates B.facilities B.reps B.owner
    let a := trueCounts x P
    transfer P (encodedGeometry x h P.M) = B.facilities.sort.map
      (handoff B.facilities B.owner (fun p => heft p.2) Δ (fun p => a.opening (.direct p))
        (incomingCount E a.activation)) := by
  let B := x.setup h P.M P.δ
  let E := coordinates B.facilities B.reps B.owner
  let a := trueCounts x P
  let op := fun p => if B.owner p = none then a.opening (.direct p) else 0
  dsimp only [transfer]
  rw [stageColumns_exact,stageCounts_exact,pieceMask_exact x h P.M P.δ P.delta.1.le,direct_scatter]
  rw [←ordered_labels x h P.M P.δ,List.map_map,List.map_map]
  erw [handoffRows_exact x h P.M P.δ P.delta.1.le Δ E op a.activation]
  apply List.map_congr_left
  intro p _
  dsimp only [Function.comp_def,handoff,op,B]
  cases (x.setup h P.M P.δ).owner (origPiece x p) <;> rfl

#print axioms transfer_poly
#print axioms transfer_exact
end
end KMeansLP.GridEncoding
