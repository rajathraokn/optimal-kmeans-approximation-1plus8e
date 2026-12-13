import OpenAIGridBackup
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

def directPrice (z : GeometryData) (j : ℕ) (p : PieceRow) :=
  let v := atPair z.1.2.1.1 j p.1
  v*v

def supplierCosts (δ : ℚ) (z : GeometryData) (j : ℕ) :=
  let ids := idsTrue z.2
  let price := fun t => bundleRadius δ z j t * bundleRadius δ z j t
  (directPieces δ z).map (directPrice z j) ++
    (ids.flatMap (fun _ => ids.map price) ++ ids.map (fun t => price (backup z t)))

theorem polyAppend {α β : Type} [Coding α] [Coding β] [Inhabited β] {f g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun v => f v ++ g v) :=
  Poly.comp (g:=fun v => (f v,g v)) Poly.list_append (Poly.pair hf hg)

@[fun_prop] theorem supplierCosts_poly (δ : ℚ) : Poly (fun v : GeometryData × ℕ => supplierCosts δ v.1 v.2) := by
  let row := fun v : GeometryData × ℕ => (idsTrue v.1.2).map (fun t =>
    bundleRadius δ v.1 v.2 t * bundleRadius δ v.1 v.2 t)
  have ids := Poly.comp idsTrue_poly (g:=fun v : GeometryData × ℕ => v.1.2) (by fun_prop)
  have hr : Poly row := by
    apply Poly.list_map
    · have r := Poly.comp (bundleRadius_poly δ) (g:=fun v : (GeometryData × ℕ) × ℕ => (v.1.1,v.1.2,v.2)) (by fun_prop)
      fun_prop (disch := assumption)
    · exact ids
  unfold supplierCosts
  apply polyAppend
  · apply Poly.list_map
    · unfold directPrice atPair atRat; fun_prop
    · exact Poly.comp (directPieces_poly δ) Poly.fst
  apply polyAppend
  · apply Poly.list_flatMap
    · exact Poly.comp hr (g:=fun v : (GeometryData × ℕ) × ℕ => v.1) (by fun_prop)
    · exact ids
  · apply Poly.list_map
    · have b := Poly.comp backup_poly (g:=fun v : (GeometryData × ℕ) × ℕ => (v.1.1,v.2)) (by fun_prop)
      have r := Poly.comp (bundleRadius_poly δ) (g:=fun v : (GeometryData × ℕ) × ℕ =>
        (v.1.1,v.1.2,backup v.1.1 v.2)) (by fun_prop (disch := assumption))
      fun_prop (disch := assumption)
    · exact ids

theorem directPrices_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    let z := encodedGeometry x h M
    (directPieces δ z).map (directPrice z j) =
      (pieces B.facilities B.owner none).sort.map (fun p => (x.I.d (enum x.I.clients j) p.1)^2) := by
  let z := encodedGeometry x h M
  let B := x.setup h M δ
  have align := projectedFilter (ordPieces x) (packPiece x) (origPiece x)
    (fun p => (ownerList δ z p).isEmpty) (fun p => decide (B.owner p = none))
    (directPrice z j) (fun p => (x.I.d (enum x.I.clients j) p.1)^2)
    (fun p hp => by rw [decide_eq_true_eq]; exact free_exact x h M δ hδ p hp)
    (fun p _ => by
      change atPair (x.view h).2.1.1 j p.1 * atPair (x.view h).2.1.1 j p.1 = _
      rw [distCF x h j p.1,pow_two]; rfl)
  rw [pack_ord x h,ordered_labels x h M δ,orderedFilter] at align
  exact align

def priceAt (x : Instance) (h M δ : ℚ) (j : Fin x.I.n) :=
  let B := x.setup h M δ
  supplierPrice (fun p : Label (Fin x.I.n) => (x.I.d j p.1)^2)
    (fun t => (unitRadius (B.bundle t) x.I.d j)^2) (nearestOther B.reps x.I.d)

theorem supplierCosts_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    supplierCosts δ (encodedGeometry x h M) j =
      (coordinates B.facilities B.reps B.owner).sort.map (priceAt x h M δ (enum x.I.clients j)) := by
  dsimp only
  rw [sorted_coordinates,List.map_append,List.map_append,List.map_map,List.map_map,List.map_flatMap]
  unfold supplierCosts
  apply congrArg₂ List.append
  · exact directPrices_exact x h M δ hδ j
  let S : Finset (Fin x.I.clients.card) := x.repSet h M
  have reps : (x.setup h M δ).reps.sort = S.sort.map (fun s => (enum x.I.clients s : Fin x.I.n)) :=
    (repOrder x h M δ).symm
  have ids : idsTrue (encodedGeometry x h M).2 = S.sort.map Fin.val := ids_sorted S
  rw [reps,ids,List.flatMap_map,List.flatMap_map,List.map_map,List.map_map]
  apply congrArg₂ List.append
  · apply congrArg List.flatten
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_def,List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [priceAt,supplierPrice,bundleRadius_exact x h M δ hδ j t,pow_two]
  · rw [List.map_map]
    apply List.map_congr_left
    intro t _
    obtain ⟨r,er,hr⟩ := backup_exact x h M δ t
    simp only [Function.comp_def,priceAt,supplierPrice,er,bundleRadius_exact x h M δ hδ j r,hr,pow_two]

#print axioms supplierCosts_exact
#print axioms supplierCosts_poly
end
end KMeansLP.GridEncoding
