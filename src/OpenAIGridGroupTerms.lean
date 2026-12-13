import OpenAIGridRawData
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

def groupEntry (δ γ : ℚ) (z : GeometryData) (s : ℕ) := (siteTag z s,groupIndices δ γ z s)
def groupTable (δ γ : ℚ) (z : GeometryData) := (idsTrue z.2).map (groupEntry δ γ z)
def fillMass (v : List (MarkCode × List ℕ) × List SquareParams) : List MassCode :=
  (v.1.zip v.2).map (fun r => (r.1.1,r.1.2,r.2))

@[fun_prop] theorem groupTable_poly (δ γ : ℚ) : Poly (groupTable δ γ) := by
  unfold groupTable
  apply Poly.list_map
  · exact Poly.pair siteTag_poly (groupIndices_poly δ γ)
  · exact Poly.comp idsTrue_poly Poly.snd

@[fun_prop] theorem fillMass_poly : Poly fillMass := by
  unfold fillMass
  apply Poly.list_map <;> fun_prop

def markAndSupport {α : Type} [LinearOrder α] {n} (E : Finset α) (t : MassTerm α (Fin n)) :=
  (tag t.mark,t.support.sort.map (fun a => E.sort.idxOf a))

theorem fillMass_eq {α : Type} [LinearOrder α] {n} (E : Finset α) (ts : List (MassTerm α (Fin n))) :
    fillMass (ts.map (markAndSupport E),ts.map numbers) =
      ts.map (fun t => (tag t.mark,t.support.sort.map (fun a => E.sort.idxOf a),numbers t)) := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp only [fillMass,List.map_cons,List.zip_cons_cons,markAndSupport] at *; rw [ih]

def groupInfo {ι : Type} [LinearOrder ι] {n} (E : Finset (Id ι (Fin n))) (D : Id ι (Fin n) → Finset (Fin n)) (s : Fin n) :=
  (tag (some s),(targetSet E D s).sort.map (position E))

theorem penalty_support {ι : Type} [LinearOrder ι] {n} (F : Finset ι) (S : Finset (Fin n))
    (units : Fin n → Finset ι) (o : ι → Option (Fin n)) (y : ι → ℚ) (γ g : ℚ) :
    S.sort.map (groupInfo (coordinates F S o) (targets S units o)) =
      (penaltyObjective F S units o y γ g).squares.map (markAndSupport (coordinates F S o)) := by
  simp only [penaltyObjective,List.map_map]
  rfl

def canonicalTargets {ι : Type} [LinearOrder ι] {n} (S : Finset (Fin n)) (units : Fin n → Finset ι)
    (o : ι → Option (Fin n)) := targets S units o

theorem targets_same {ι : Type} [LinearOrder ι] {n} {d : DecidableEq ι} (S : Finset (Fin n))
    (units : Fin n → Finset ι) (o : ι → Option (Fin n)) :
    @targets ι (Fin n) d _ S units o = canonicalTargets S units o := by
  rw [Subsingleton.elim d (inferInstance : LinearOrder ι).toDecidableEq]
  rfl

theorem groupTable_exact (x : Instance) (h M δ γ : ℚ) (hδ : 0 ≤ δ) :
    let B := x.setup h M δ
    groupTable δ γ (encodedGeometry x h M) = B.reps.sort.map (groupInfo
      (coordinates B.facilities B.reps B.owner) (canonicalTargets B.reps B.unit B.owner)) := by
  dsimp only
  change (idsTrue (SparseGraph.ListOperation.setView _)).map _ = _
  erw [ids_sorted,←repOrder x h M δ,List.map_map,List.map_map]
  apply List.map_congr_left
  intro s _
  change (siteTag (encodedGeometry x h M) s.val,groupIndices δ γ (encodedGeometry x h M) s.val) = _
  refine Prod.ext (siteTag_exact x h M s) ?_
  dsimp only [Function.comp_def,groupInfo]
  rw [groupIndices_exact x h M δ γ hδ s]
  simp only [targets_same,position_eq]

def penaltyCode (δ γ g : ℚ) (z : GeometryData) : RawCode :=
  (0,[],fillMass (groupTable δ γ z,penaltyParams δ γ g z))

@[fun_prop] theorem penaltyCode_poly (δ γ g : ℚ) : Poly (penaltyCode δ γ g) := by
  unfold penaltyCode
  exact Poly.pair (by fun_prop) (Poly.pair (by fun_prop)
    (Poly.comp fillMass_poly (Poly.pair (groupTable_poly δ γ) (penaltyParams_poly δ γ g))))

theorem penalty_raw {ι : Type} [LinearOrder ι] {n} (F : Finset ι) (S : Finset (Fin n))
    (units : Fin n → Finset ι) (o : ι → Option (Fin n)) (y : ι → ℚ) (γ g : ℚ) :
    let E := coordinates F S o
    let J := penaltyObjective F S units o y γ g
    (0,[],fillMass (S.sort.map (groupInfo E (targets S units o)),J.squares.map numbers)) = rawCode E J := by
  dsimp only
  rw [penalty_support F S units o y γ g,fillMass_eq]
  rfl

set_option maxHeartbeats 600000 in
theorem penaltyCode_exact (x : Instance) (h M δ γ g : ℚ) (hδ : 0 ≤ δ) :
    let B := x.setup h M δ
    penaltyCode δ γ g (encodedGeometry x h M) = rawCode (coordinates B.facilities B.reps B.owner)
      (penaltyObjective B.facilities B.reps B.unit B.owner (fun p => heft p.2) γ g) := by
  dsimp only
  unfold penaltyCode
  rw [groupTable_exact x h M δ γ hδ,penaltyParams_exact x h M δ γ g hδ]
  let B := x.setup h M δ
  exact penalty_raw B.facilities B.reps B.unit B.owner (fun p => heft p.2) γ g

#print axioms penaltyCode_exact
#print axioms penaltyCode_poly
end
end KMeansLP.GridEncoding

