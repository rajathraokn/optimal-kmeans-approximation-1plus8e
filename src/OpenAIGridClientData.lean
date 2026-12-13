import OpenAIGridNearPrices
import OpenAIGridNearSquares
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

def clientData (M δ γ T g ν : ℚ) (z : GeometryData) (j : ℕ) : RawCode :=
  (fixedTerm M δ T g ν z j, if nearBit M δ T z j then
    (nearLinear δ γ g z j,nearSquares δ γ g (1-1/(δ*M)) (lossScale M δ T z j) ν z j)
    else (farLinear δ γ g z j (repOf M z j),[]))

@[fun_prop] theorem clientData_poly (M δ γ T g ν : ℚ) :
    Poly (fun v : GeometryData × ℕ => clientData M δ γ T g ν v.1 v.2) := by
  have far := Poly.comp (farLinear_poly δ γ g) (g:=fun v : GeometryData × ℕ => (v.1,v.2,repOf M v.1 v.2))
    (Poly.pair Poly.fst (Poly.pair Poly.snd (repOf_poly M)))
  exact Poly.pair (fixedTerm_poly M δ T g ν) (Poly.ite (nearBit_poly M δ T)
    (Poly.pair (nearLinear_poly δ γ g) (nearSquares_poly M δ γ T g _ ν)) (Poly.pair far (by fun_prop)))

def actualClient (x : Instance) (h M δ T g ν : ℚ) (j : Fin x.I.n) :=
  let B := x.setup h M δ
  let y := fun p : Label (Fin x.I.n) => heft p.2
  let s := representative B.reps B.floorCost x.I.d M j
  let near := ¬ (T^2*B.floorCost j < (farScale B x.I.d y s)^2)
  let price := fun p : Label (Fin x.I.n) => (x.I.d j p.1)^2
  let L := (2*M+(1+δ)*T)^2*B.floorCost j
  let p0 := 1-1/(δ*M)
  let supplier := supplierPrice price (fun t => (unitRadius (B.bundle t) x.I.d j)^2) (nearestOther B.reps x.I.d)
  (if near then nearObjective (B.unit j) B.facilities B.reps B.unit B.owner y price g p0 L ν
   else farObjective B.facilities B.reps B.unit B.owner y price supplier s g p0)


set_option maxHeartbeats 600000 in
theorem clientData_exact (x : Instance) (h M δ γ T g ν : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    clientData M δ γ T g ν (encodedGeometry x h M) j =
      rawCode (coordinates B.facilities B.reps B.owner) (actualClient x h M δ T g ν (enum x.I.clients j)) := by
  let B := x.setup h M δ
  let c := (enum x.I.clients j : Fin x.I.n)
  let p0 := 1-1/(δ*M)
  let z := encodedGeometry x h M
  have loss : lossScale M δ T z j = (2*M+(1+δ)*T)^2*B.floorCost c := by
    unfold lossScale
    change _*atRat (floored (x.view h)) j = _
    rw [atFloor x h M δ j,pow_two]
  obtain ⟨r,rep,hr⟩ := repOf_exact x h M δ j
  dsimp only
  refine Prod.ext (fixedTerm_exact x h M δ T g ν hδ j) ?_
  unfold clientData actualClient
  dsimp only
  by_cases hn : nearBit M δ T z j = true
  · rw [ite_eq_left hn,ite_eq_left ((nearBit_exact x h M δ T hδ j).mp hn),loss]
    refine Prod.ext ?_ (nearSquares_exact x h M δ γ g p0 _ ν hδ j)
    rw [nearLinear_exact x h M δ γ g hδ j]
    simp only [rawCode,nearObjective,List.map_map]
    rfl
  · have far := mt (nearBit_exact x h M δ T hδ j).mpr hn
    rw [ite_eq_right hn,ite_eq_right far,rep,←hr]
    refine Prod.ext ?_ rfl
    rw [farLinear_exact x h M δ γ g hδ j r]
    simp only [rawCode,farObjective,List.map_map,targets_same]
    rfl

#print axioms clientData_poly
#print axioms clientData_exact
end
end KMeansLP.GridEncoding
