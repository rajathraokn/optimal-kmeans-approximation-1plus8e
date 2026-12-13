import OpenAIGridDirectMasks
import OpenAIGridPricedIndices
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

def nearLinear (δ γ g : ℚ) (z : GeometryData) (j : ℕ) :=
  priced g (true,0) (clientIndices δ γ z j) (supplierCosts δ z j)

@[fun_prop] theorem nearLinear_poly (δ γ g : ℚ) :
    Poly (fun v : GeometryData × ℕ => nearLinear δ γ g v.1 v.2) :=
  Poly.comp (priced_poly g) (Poly.pair (by fun_prop)
    (Poly.pair (clientIndices_poly δ γ) (supplierCosts_poly δ)))

theorem direct_subset {ι κ : Type} [LinearOrder ι] [LinearOrder κ] (F A : Finset ι) (S : Finset κ)
    (o : ι → Option κ) (sub : A ⊆ F) :
    ∀ p ∈ (pieces A o none).sort, Id.direct p ∈ coordinates F S o := by
  intro p hp
  have hh : Id.direct p ∈ (pieces A o none).sort.map (Id.direct (κ:=κ)) :=
    List.mem_map.mpr ⟨p,hp,rfl⟩
  rw [←direct_filter F A S o sub] at hh
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_filter.mp hh).1

theorem nearLinear_exact (x : Instance) (h M δ γ g : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    let E := coordinates B.facilities B.reps B.owner
    let c := (enum x.I.clients j : Fin x.I.n)
    nearLinear δ γ g (encodedGeometry x h M) j =
      (pieces (B.unit c) B.owner none).sort.map
        (fun p => ((true,0),position E (.direct p),g*(x.I.d c p.1)^2)) := by
  let B := x.setup h M δ
  let c := (enum x.I.clients j : Fin x.I.n)
  have sub : B.unit c ⊆ B.facilities := fun _ hp => (Finset.mem_filter.mp hp).1
  dsimp only
  rw [nearLinear,clientIndices_exact x h M δ γ hδ j,supplierCosts_exact x h M δ hδ j]
  simp only [position_eq]
  exact priced_exact _ _ Id.direct (direct_subset _ _ _ _ sub) g (true,0) (priceAt x h M δ c)

#print axioms nearLinear_exact
#print axioms nearLinear_poly
end
end KMeansLP.GridEncoding
