import OpenAIGridFarB
import OpenAIGridSecondInput
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansStageB KMeansGridPrecision KMeansLinkedGrid

def clientB {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (z : GeometryData) (j : ℕ) :=
  if nearBit P.M P.δ P.T z j then
    nearB (1/(Δ:ℚ)) P.ν (allocated z j,pieceMask P.δ z,transfer P z,nominalPieces P z,allCosts z j,
      lossScale P.M P.δ P.T z j)
  else farB (1/(Δ:ℚ)) (ownership P.δ z (repOf P.M z j),allCosts z j)

set_option maxHeartbeats 600000 in
theorem clientB_poly {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    Poly (fun v : GeometryData × ℕ => clientB P v.1 v.2) := by
  have t := Poly.comp (transfer_poly P) (g:=fun v : GeometryData × ℕ => v.1) Poly.fst
  have m := Poly.comp (nominalPieces_poly P) (g:=fun v : GeometryData × ℕ => v.1) Poly.fst
  have b := Poly.comp (pieceMask_poly P.δ) (g:=fun v : GeometryData × ℕ => v.1) Poly.fst
  have near := Poly.comp (nearB_poly (1/(Δ:ℚ)) P.ν) (Poly.pair allocated_poly
    (Poly.pair b (Poly.pair t (Poly.pair m (Poly.pair allCosts_poly (lossScale_poly P.M P.δ P.T))))))
  have own := Poly.comp (ownership_poly P.δ) (Poly.pair Poly.fst (repOf_poly P.M))
  have far := Poly.comp (farB_poly (1/(Δ:ℚ))) (Poly.pair own allCosts_poly)
  exact Poly.ite (nearBit_poly P.M P.δ P.T) near far

abbrev Site (x : Instance) := Fin x.I.n
abbrev Supplier (x : Instance) := Site x ⊕ Label (Site x)
local instance (priority := high) {n : ℕ} : DecidableEq (Label (Fin n)) :=
  (@KMeansGridInput.labelOrder (Fin n) _).toDecidableEq

def planB (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h)
    (H : Site x → Finset (Label (Site x))) (need ceil : Site x → Supplier x → ℚ) (j : Site x) :
    KMeansStageB.Plan (Label (Site x)) (Supplier x) :=
  let B := x.setup h P.M P.δ
  let r := representative B.reps B.floorCost x.I.d P.M j
  let near := ¬ (P.T^2*B.floorCost j < (farScale B x.I.d (fun p => heft p.2) r)^2)
  if near then
    .near (H j) ((B.unit j).filter (fun i => B.owner i ≠ none))
      (fun i => if i ∈ B.unit j ∧ B.owner i = none then 1/(Δ:ℚ) * ((trueCounts x P).nominal (.direct i):ℚ) else 0)
      ((2*P.M+(1+P.δ)*P.T)^2*B.floorCost j) P.ν
  else .far (B.facilities.image (claudeGroup B.owner)) (claudeGroup B.owner) (.inl r) (need j) (ceil j)

def piecePrices (x : Instance) (j : Site x) (p : Label (Site x)) := (x.I.d j p.1)^2

theorem adjust_near {α κ : Type} [LinearOrder α] [DecidableEq κ] (F A H : Finset α)
    {n} (o : α → Option (Fin n)) (q : Point α) (m : α → ℕ) (price : Point α) (L g ν : ℚ) :
    nearB g ν (nearInput F A (fun i => decide (o i=none)) q m price L) =
      modelCode F (model F g q price
        (.near H (A.filter (fun i => o i ≠ none))
          (fun i => if i ∈ A ∧ o i=none then g*(m i:ℚ) else 0) L ν : KMeansStageB.Plan α κ)) := by
  rw [nearB_exact F A H]
  simp only [decide_eq_true_eq,ne_eq]
  rfl

theorem assigned_canon (x : Instance) (h M δ : ℚ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    allocated (encodedGeometry x h M) j =
      B.facilities.sort.map (fun p => decide (p ∈ B.unit (enum x.I.clients j))) := by
  dsimp only
  rw [allocated_exact x h M δ j]
  apply List.map_congr_left
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

set_option maxHeartbeats 600000 in
theorem clientB_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h)
    (H : Site x → Finset (Label (Site x))) (need ceil : Site x → Supplier x → ℚ)
    (j : Fin x.I.clients.card) :
    let B := x.setup h P.M P.δ
    let a := (enum x.I.clients j : Site x)
    clientB P (encodedGeometry x h P.M) j =
      modelCode B.facilities (model B.facilities (1/(Δ:ℚ)) (trueTransfer x P)
        (piecePrices x a) (planB x P H need ceil a)) := by
  let B := x.setup h P.M P.δ
  let a := (enum x.I.clients j : Site x)
  let z := encodedGeometry x h P.M
  let L := (2*P.M+(1+P.δ)*P.T)^2*B.floorCost a
  have loss : lossScale P.M P.δ P.T z j = L := by
    unfold lossScale L
    change _*atRat (floored (x.view h)) j = _
    rw [atFloor x h P.M P.δ j,pow_two]
  dsimp only [clientB,planB]
  rw [allCosts_exact x h P.M P.δ j]
  by_cases hn : nearBit P.M P.δ P.T z j = true
  · rw [ite_eq_left hn,ite_eq_left ((nearBit_exact x h P.M P.δ P.T P.delta.1.le j).mp hn),
      assigned_canon x h P.M P.δ j,pieceMask_exact x h P.M P.δ P.delta.1.le,
      nominalPieces_exact,transfer_exact,loss]
    have eq := adjust_near (κ:=Supplier x) B.facilities (B.unit a) (H a) B.owner (trueTransfer x P)
      (fun p => (trueCounts x P).nominal (.direct p)) (piecePrices x a) L (1/(Δ:ℚ)) P.ν
    convert eq using 2
    simp only [nearInput,decide_eq_true_eq]
    rfl
  · have far := mt (nearBit_exact x h P.M P.δ P.T P.delta.1.le j).mpr hn
    obtain ⟨r,rep,hr⟩ := repOf_exact x h P.M P.δ j
    rw [ite_eq_right hn,ite_eq_right far,rep,ownership_exact x h P.M P.δ P.delta.1.le r,←hr]
    exact farB_exact B.facilities B.owner (enum x.I.clients r) (trueTransfer x P) (piecePrices x a) (1/(Δ:ℚ)) (need a) (ceil a)

#print axioms clientB_exact
#print axioms clientB_poly
end
end KMeansLP.GridEncoding
