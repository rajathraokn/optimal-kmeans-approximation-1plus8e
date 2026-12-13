import OpenAIGridSupplierCosts
import OpenAIGridRawData
import OpenAIGridIndexedMasks
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE


def priced (g : ℚ) (m : MarkCode) (indices : List ℕ) (costs : List ℚ) : List LinCode :=
  indices.map (fun i => (m,i,g*atRat costs i))

@[fun_prop] theorem priced_poly (g : ℚ) :
    Poly (fun v : MarkCode × List ℕ × List ℚ => priced g v.1 v.2.1 v.2.2) := by
  unfold priced atRat
  apply Poly.list_map <;> fun_prop

theorem priced_exact {α β : Type} [LinearOrder α] (E : Finset α) (l : List β) (f : β → α)
    (sub : ∀ a ∈ l, f a ∈ E) (g : ℚ) (m : MarkCode) (price : α → ℚ) :
    priced g m (l.map (fun a => E.sort.idxOf (f a))) (E.sort.map price) =
      l.map (fun a => (m,E.sort.idxOf (f a),g*price (f a))) := by
  rw [priced,List.map_map]
  apply List.map_congr_left
  intro a ha
  have he : f a ∈ E.sort := by simpa only [Finset.mem_sort] using sub a ha
  have b := List.idxOf_lt_length_iff.mpr he
  simp [atRat,List.getElem?_map,List.getElem?_eq_getElem b,List.getElem_idxOf]

def farLinear (δ γ g : ℚ) (z : GeometryData) (j s : ℕ) :=
  priced g (siteTag z s) (groupIndices δ γ z s) (supplierCosts δ z j)

@[fun_prop] theorem farLinear_poly (δ γ g : ℚ) :
    Poly (fun v : GeometryData × ℕ × ℕ => farLinear δ γ g v.1 v.2.1 v.2.2) := by
  have tagp := Poly.comp siteTag_poly (g:=fun v : GeometryData × ℕ × ℕ => (v.1,v.2.2)) (by fun_prop)
  have ix := Poly.comp (groupIndices_poly δ γ) (g:=fun v : GeometryData × ℕ × ℕ => (v.1,v.2.2)) (by fun_prop)
  have price := Poly.comp (supplierCosts_poly δ) (g:=fun v : GeometryData × ℕ × ℕ => (v.1,v.2.1)) (by fun_prop)
  exact Poly.comp (priced_poly g) (Poly.pair tagp (Poly.pair ix price))

def position {α : Type} [LinearOrder α] (E : Finset α) (a : α) := E.sort.idxOf a

private theorem same_index {α : Type} {a : α} {l : List α} {d e : DecidableEq α} :
    @List.idxOf α (@instBEqOfDecidableEq α d) a l = @List.idxOf α (@instBEqOfDecidableEq α e) a l := by
  rw [Subsingleton.elim d e]

theorem position_eq {n : ℕ} (E : Finset (Id (Label (Fin n)) (Fin n))) (a : Id (Label (Fin n)) (Fin n)) :
    E.sort.idxOf a = position E a := by
  unfold position
  apply same_index

theorem farLinear_exact (x : Instance) (h M δ γ g : ℚ) (hδ : 0 ≤ δ) (j s : Fin x.I.clients.card) :
    let B := x.setup h M δ
    let E := coordinates B.facilities B.reps B.owner
    let t := (enum x.I.clients s : Fin x.I.n)
    let A := targetSet E (targets B.reps B.unit B.owner) t
    farLinear δ γ g (encodedGeometry x h M) j s =
      A.sort.map (fun e => (tag (some t),position E e,g*priceAt x h M δ (enum x.I.clients j) e)) := by
  let B := x.setup h M δ
  let E := coordinates B.facilities B.reps B.owner
  let t := (enum x.I.clients s : Fin x.I.n)
  let A := targetSet E (targets B.reps B.unit B.owner) t
  dsimp only
  rw [farLinear,groupIndices_exact x h M δ γ hδ s,siteTag_exact,supplierCosts_exact x h M δ hδ j]
  have sub : ∀ e ∈ A.sort,id e ∈ E := by
    intro e he
    rw [Finset.mem_sort] at he
    exact (Finset.mem_filter.mp he).1
  simp only [position_eq]
  exact priced_exact E A.sort id sub g (tag (some t)) (priceAt x h M δ (enum x.I.clients j))

#print axioms farLinear_exact
#print axioms farLinear_poly
end
end KMeansLP.GridEncoding
