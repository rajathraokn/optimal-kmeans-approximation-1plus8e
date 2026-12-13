import OpenAIGridGroupTerms
import OpenAIGridVaryingParams
import OpenAIGridDirectMasks
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

theorem near_support {ι : Type} [LinearOrder ι] {n} (A F : Finset ι) (S : Finset (Fin n))
    (units : Fin n → Finset ι) (o : ι → Option (Fin n)) (y price : ι → ℚ) (g p0 L ν : ℚ) :
    let E := coordinates F S o
    ((true,0),(pieces A o none).sort.map (fun p => position E (.direct p))) ::
      S.sort.map (groupInfo E (targets S units o)) =
      (nearObjective A F S units o y price g p0 L ν).squares.map (markAndSupport E) := by
  simp only [nearObjective,List.map_map,List.map_cons]
  refine congrArg₂ List.cons ?_ rfl
  dsimp only [markAndSupport]
  rw [direct_order,List.map_map]
  rfl

theorem near_raw {ι : Type} [LinearOrder ι] {n} (A F : Finset ι) (S : Finset (Fin n))
    (units : Fin n → Finset ι) (o : ι → Option (Fin n)) (y price : ι → ℚ) (g p0 L ν : ℚ) :
    let E := coordinates F S o
    let J := nearObjective A F S units o y price g p0 L ν
    fillMass (((true,0),(pieces A o none).sort.map (fun p => position E (.direct p))) ::
      S.sort.map (groupInfo E (targets S units o)),J.squares.map numbers) =
      (rawCode E J).2.2 := by
  dsimp only
  rw [near_support A F S units o y price g p0 L ν,fillMass_eq]
  rfl

def nearSquares (δ γ g p0 L ν : ℚ) (z : GeometryData) (j : ℕ) :=
  fillMass (((true,0),clientIndices δ γ z j)::groupTable δ γ z,nearParams δ g p0 L ν z j)

@[fun_prop] theorem nearSquares_poly (M δ γ T g p0 ν : ℚ) :
    Poly (fun v : GeometryData × ℕ => nearSquares δ γ g p0 (lossScale M δ T v.1 v.2) ν v.1 v.2) :=
  Poly.comp fillMass_poly (Poly.pair (Poly.comp Poly.list_cons
    (Poly.pair (Poly.pair (by fun_prop) (clientIndices_poly δ γ))
      (Poly.comp (groupTable_poly δ γ) Poly.fst))) (varyingParams_poly M δ T g p0 ν))

theorem nearSquares_exact (x : Instance) (h M δ γ g p0 L ν : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    let a := (enum x.I.clients j : Fin x.I.n)
    let E := coordinates B.facilities B.reps B.owner
    let J := nearObjective (B.unit a) B.facilities B.reps B.unit B.owner (fun p => heft p.2)
      (fun p => (x.I.d a p.1)^2) g p0 L ν
    nearSquares δ γ g p0 L ν (encodedGeometry x h M) j = (rawCode E J).2.2 := by
  dsimp only
  unfold nearSquares
  rw [clientIndices_exact x h M δ γ hδ j,groupTable_exact x h M δ γ hδ,
    nearParams_exact x h M δ g p0 L ν hδ j]
  simp only [position_eq]
  let B := x.setup h M δ
  let a := (enum x.I.clients j : Fin x.I.n)
  exact near_raw (B.unit a) B.facilities B.reps B.unit B.owner (fun p => heft p.2)
    (fun p => (x.I.d a p.1)^2) g p0 L ν

#print axioms nearSquares_poly
#print axioms nearSquares_exact
end
end KMeansLP.GridEncoding
