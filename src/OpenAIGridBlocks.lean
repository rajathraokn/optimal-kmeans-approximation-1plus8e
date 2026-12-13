import OpenAIGridManyRun
import OpenAIGridScatter
import OpenAIGridGroupTerms
import ClipHandoff
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansClipHandoff

def ownership (δ : ℚ) (z : GeometryData) (s : ℕ) :=
  (pieceList z.1).map (fun p => Poly.natMember (ownerList δ z p,s))
def bundleBlocks (δ : ℚ) (z : GeometryData) :=
  (idsTrue z.2).map (fun s => selectedIndices (ownership δ z s)) ++
    (selectedIndices (pieceMask δ z)).map (fun i => [i])

@[fun_prop] theorem ownership_poly (δ : ℚ) :
    Poly (fun v : GeometryData × ℕ => ownership δ v.1 v.2) := by
  unfold ownership
  have own := Poly.comp (ownerList_poly δ) (g:=fun v : (GeometryData × ℕ) × PieceRow => (v.1.1,v.2)) (by fun_prop)
  apply Poly.list_map <;> fun_prop (disch := assumption)

@[fun_prop] theorem bundleBlocks_poly (δ : ℚ) : Poly (bundleBlocks δ) := by
  unfold bundleBlocks
  apply Poly.comp Poly.list_append (g:=fun z : GeometryData =>
    ((idsTrue z.2).map (fun s => selectedIndices (ownership δ z s)),
      (selectedIndices (pieceMask δ z)).map (fun i => [i])))
  apply Poly.pair
  · apply Poly.list_map
    · exact Poly.comp selectedIndices_poly (ownership_poly δ)
    · exact Poly.comp idsTrue_poly Poly.snd
  · apply Poly.list_map
    · fun_prop
    · exact Poly.comp selectedIndices_poly (pieceMask_poly δ)

theorem ownership_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (s : Fin x.I.clients.card) :
    let B := x.setup h M δ
    ownership δ (encodedGeometry x h M) s =
      B.facilities.sort.map (fun p => decide (B.owner p = some (enum x.I.clients s))) := by
  dsimp only
  change (pieceList (x.view h)).map _ = _
  rw [←pack_ord,←ordered_labels x h M δ,List.map_map,List.map_map]
  apply List.map_congr_left
  intro p hp
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply,Function.comp_apply,decide_eq_true_eq]
  exact owned_exact x h M δ hδ s p hp

theorem piece_indices {α : Type} [LinearOrder α] {n} (F : Finset α) (o : α → Option (Fin n)) (s : Option (Fin n)) :
    selectedIndices (F.sort.map (fun i => decide (o i=s))) =
      (pieces F o s).sort.map (fun k => F.sort.idxOf k) := by
  rw [selectedIndices_exact _ (Finset.sort_nodup _ _),orderedFilter]
  rfl

theorem blockList_eq {α : Type} [LinearOrder α] {n} (F : Finset α) (S : Finset (Fin n)) (o : α → Option (Fin n)) :
    blockList F (blocks F S o) =
      S.sort.map (fun s => selectedIndices (F.sort.map (fun i => decide (o i=some s)))) ++
      (selectedIndices (F.sort.map (fun i => decide (o i=none)))).map (fun i => [i]) := by
  simp only [blockList,blocks,List.map_append,List.map_map,Function.comp_def,piece_indices,
    Finset.sort_singleton,List.map_cons,List.map_nil]

#print axioms bundleBlocks_poly
#print axioms blockList_eq
end
end KMeansLP.GridEncoding
