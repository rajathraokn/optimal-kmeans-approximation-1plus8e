import OpenAIGridOrderedPoints
import OpenAIGridSupportIndices
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

theorem singleTarget (x : Instance) (s t : Fin x.I.clients.card) :
    Poly.natMember ([t.val],s.val) = decide ((enum x.I.clients s : Fin x.I.n) ∈ ({(enum x.I.clients t : Fin x.I.n)} : Finset _)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Poly.natMember_true,List.mem_singleton,decide_eq_true_eq,Finset.mem_singleton,Fin.val_inj]
  exact ⟨fun h => h ▸ rfl,fun h => (enum x.I.clients).injective (Subtype.ext h)⟩

theorem directTargets_ordered (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (s : Fin x.I.clients.card) :
    let B := x.setup h M δ
    ((directRows δ (encodedGeometry x h M)).map (fun r => Poly.natMember (r.2.2,s.val))) =
      (pieces B.facilities B.owner none).sort.map (fun p =>
        decide ((enum x.I.clients s : Fin x.I.n) ∈ targets B.reps B.unit B.owner (.direct p))) := by
  let B := x.setup h M δ
  let z := encodedGeometry x h M
  dsimp only
  unfold directRows directPieces
  rw [List.map_map]
  change ((pieceList (x.view h)).filter _).map _ = _
  rw [←pack_ord]
  have align := projectedFilter (ordPieces x) (packPiece x) (origPiece x)
    (fun p => (ownerList δ z p).isEmpty) (fun p => decide (B.owner p = none))
    (fun p => Poly.natMember (directTargets δ z p,s.val))
    (fun p => decide ((enum x.I.clients s : Fin x.I.n) ∈ targets B.reps B.unit B.owner (.direct p)))
    (fun p hp => by rw [decide_eq_true_eq]; exact free_exact x h M δ hδ p hp)
    (fun p hp => by
      apply Bool.eq_iff_iff.mpr
      rw [Poly.natMember_true,decide_eq_true_eq]
      exact targets_exact x h M δ hδ p hp s)
  rw [ordered_labels x h M δ,orderedFilter] at align
  exact align

def flags (s : ℕ) (rows : StarTables) := (targetLists rows).map (fun ls => Poly.natMember (ls,s))
@[fun_prop] theorem flags_poly : Poly (fun v : StarTables × ℕ => flags v.2 v.1) := by
  unfold flags
  apply Poly.list_map
  · fun_prop
  · exact Poly.comp targetLists_poly (g:=fun v : StarTables × ℕ => v.1) (by fun_prop)

theorem flags_exact (x : Instance) (h M δ γ : ℚ) (hδ : 0 ≤ δ) (s : Fin x.I.clients.card) :
    let B := x.setup h M δ
    flags s (starTables δ γ (encodedGeometry x h M)) = (coordinates B.facilities B.reps B.owner).sort.map
      (fun e => decide ((enum x.I.clients s : Fin x.I.n) ∈ targets B.reps B.unit B.owner e)) := by
  dsimp only
  rw [sorted_coordinates,List.map_append,List.map_append,List.map_map,List.map_map,List.map_flatMap]
  unfold flags targetLists starTables
  simp only [List.map_append,List.map_map]
  apply congrArg₂ List.append
  · exact directTargets_ordered x h M δ hδ s
  apply congrArg₂ List.append
  · erw [pairRows_exact x h M δ hδ,List.map_flatMap,←repOrder x h M δ,List.flatMap_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_def]
    erw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro v _
    exact singleTarget x s t
  · erw [extraRows_exact x h M δ γ hδ,List.map_map,←repOrder x h M δ,List.map_map]
    apply List.map_congr_left
    intro t _
    exact singleTarget x s t

#print axioms flags_exact
end
end KMeansLP.GridEncoding
