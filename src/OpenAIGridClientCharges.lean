import OpenAIGridObjectiveInput
import OpenAIGridHandoffCounts
import ClientObjectives

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder

/-- Select a client unit or the complete facility list, and a free or owned piece.
Modes 0, 1, and 2 mean free, owned by a specified representative, and owned by anyone. -/
abbrev SliceQuery := (Bool × ℕ) × (ℕ × ℕ)
def chargeMask (δ : ℚ) (z : GeometryData) (a : SliceQuery) (p : PieceRow) :=
  let ids := ownerList δ z p
  let op := if decide (a.1.2=0) then ids.isEmpty else if decide (a.1.2=1) then Poly.natMember (ids,a.2.2) else !ids.isEmpty
  (!a.1.1 || isAssigned (allocationRows z.1) a.2.1 p) && op

@[fun_prop] theorem chargeMask_poly (δ : ℚ) :
    Poly (fun v : GeometryData × SliceQuery × PieceRow => chargeMask δ v.1 v.2.1 v.2.2) := by
  have own := Poly.comp (ownerList_poly δ) (g:=fun v : GeometryData × SliceQuery × PieceRow => (v.1,v.2.2)) (by fun_prop)
  unfold chargeMask isAssigned atPair atRat
  fun_prop (disch := assumption)

def chargeSum (δ : ℚ) (weighted : Bool) (z : GeometryData) (a : SliceQuery) :=
  ((pieceList z.1).map (fun p =>
    let d := atPair z.1.2.1.1 a.2.1 p.1
    if chargeMask δ z a p then (p.2.2-p.2.1)*(if weighted then d*d else 1) else 0)).sum

@[fun_prop] theorem chargeSum_poly (δ : ℚ) (weighted : Bool) :
    Poly (fun v : GeometryData × SliceQuery => chargeSum δ weighted v.1 v.2) := by
  unfold chargeSum
  apply Poly.comp Poly.rat_sum
  apply Poly.list_map
  · have hm := Poly.comp (chargeMask_poly δ) (g:=fun v : (GeometryData × SliceQuery) × PieceRow => (v.1.1,v.1.2,v.2)) (by fun_prop)
    unfold atPair atRat
    cases weighted <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> apply Poly.ite <;> fun_prop (disch := assumption)
  · exact Poly.comp pieceList_poly (g:=fun v : GeometryData × SliceQuery => v.1.1) (by fun_prop)

theorem free_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (p : OrdPiece x) (hp : p ∈ ordPieces x) :
    (ownerList δ (encodedGeometry x h M) (packPiece x p)).isEmpty = true ↔ (x.setup h M δ).owner (origPiece x p) = none := by
  rcases p with ⟨i,lo,hi⟩
  have hm : (i.val,lo,hi) ∈ pieceList (x.view h) := by
    rw [←pack_ord]; exact List.mem_map.mpr ⟨(i,lo,hi),hp,rfl⟩
  obtain ⟨o,how,ho⟩ := owner_exact x h M δ hδ i lo hi hm
  change (ownerList δ (encodedGeometry x h M) (i.val,lo,hi)).isEmpty = true ↔
    (x.setup h M δ).owner ((enum x.F i : Fin x.I.n),lo,hi) = none
  rw [how,ho]
  cases o <;> simp

theorem chargeSum_exact (x : Instance) (h M δ : ℚ) (weighted : Bool) (a : SliceQuery)
    (j : Fin x.I.clients.card) (hj : a.2.1=j.val) (U : Finset (Label (Fin x.I.n)))
    (sub : U ⊆ (x.setup h M δ).facilities)
    (mask : ∀ p ∈ ordPieces x,chargeMask δ (encodedGeometry x h M) a (packPiece x p) = true ↔ origPiece x p ∈ U) :
    chargeSum δ weighted (encodedGeometry x h M) a =
      ∑ p ∈ U,heft p.2 * (if weighted then (x.I.d (enum x.I.clients j) p.1)^2 else 1) := by
  let v := fun p : PieceRow => if chargeMask δ (encodedGeometry x h M) a p then
    (p.2.2-p.2.1)*(if weighted then (atPair (x.view h).2.1.1 a.2.1 p.1)^2 else 1) else 0
  let w := fun p : Label (Fin x.I.n) => heft p.2*(if weighted then (x.I.d (enum x.I.clients j) p.1)^2 else 1)
  have he := sum_pieces x h M δ v (fun p => if p ∈ U then w p else 0) (fun p hp => by
    unfold v
    rw [if_congr (mask p hp) rfl rfl,hj]
    have dist := distCF x h j p.1
    unfold packPiece origPiece w heft
    rw [dist])
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub] at he
  apply Eq.trans _ he
  unfold chargeSum
  change ((pieceList (x.view h)).map _).sum = _
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  by_cases hm : chargeMask δ (encodedGeometry x h M) a p = true
  · simp only [v,hm,ite_true,pow_two]; rfl
  · simp only [v,ite_eq_right hm]

def nearBase (δ g p0 L ν : ℚ) (z : GeometryData) (j : ℕ) :=
  (1/p0)*chargeSum δ true z ((true,2),j,j)+L*(g*(1/p0)/(4*ν)+ν)
def farBase (δ p0 : ℚ) (z : GeometryData) (j s : ℕ) :=
  (1/p0)*chargeSum δ true z ((false,1),j,s)
def clientOverlap (δ : ℚ) (z : GeometryData) (j s : ℕ) :=
  chargeSum δ false z ((true,1),j,s)/ownerMass δ z s
def freeMass (δ : ℚ) (z : GeometryData) (j : ℕ) :=
  chargeSum δ false z ((true,0),j,j)

theorem nearCharge_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    let A := B.unit (enum x.I.clients j)
    chargeSum δ true (encodedGeometry x h M) ((true,2),j.val,j.val) =
      ∑ p ∈ A \ pieces A B.owner none,heft p.2*(x.I.d (enum x.I.clients j) p.1)^2 := by
  dsimp only
  apply chargeSum_exact x h M δ true _ j rfl
  · intro p hp; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  · intro p hp
    change (isAssigned (allocationRows (x.view h)) j (packPiece x p) &&
      !(ownerList δ (encodedGeometry x h M) (packPiece x p)).isEmpty) = true ↔ _
    rw [Bool.and_eq_true,Bool.not_eq_true',assigned_exact x h M δ j p hp,Bool.eq_false_iff]
    have he := free_exact x h M δ hδ p hp
    simp only [Finset.mem_sdiff,pieces,Finset.mem_filter]
    tauto

theorem farCharge_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (j s : Fin x.I.clients.card) :
    let B := x.setup h M δ
    chargeSum δ true (encodedGeometry x h M) ((false,1),j.val,s.val) =
      ∑ p ∈ pieces B.facilities B.owner (some (enum x.I.clients s)),heft p.2*(x.I.d (enum x.I.clients j) p.1)^2 := by
  dsimp only
  apply chargeSum_exact x h M δ true _ j rfl
  · exact Finset.filter_subset _ _
  · intro p hp
    have mem : origPiece x p ∈ (x.setup h M δ).facilities := by
      rw [←labels,List.mem_toFinset]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
    change Poly.natMember (ownerList δ (encodedGeometry x h M) (packPiece x p),s.val) = true ↔ _
    rw [pieces,Finset.mem_filter,and_iff_right mem]
    exact owned_exact x h M δ hδ s p hp

theorem freeMass_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    freeMass δ (encodedGeometry x h M) j = pieceMass (B.unit (enum x.I.clients j)) B.owner (fun p => heft p.2) none := by
  let B := x.setup h M δ
  let U := B.unit (enum x.I.clients j)
  let A := pieces U B.owner none
  have eq := chargeSum_exact x h M δ false ((true,0),j.val,j.val) j rfl A
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) (fun p hp => by
      change (isAssigned (allocationRows (x.view h)) j (packPiece x p) &&
        (ownerList δ (encodedGeometry x h M) (packPiece x p)).isEmpty) = true ↔ _
      rw [Bool.and_eq_true,assigned_exact x h M δ j p hp,free_exact x h M δ hδ p hp]
      unfold A pieces
      rw [Finset.mem_filter])
  simpa only [freeMass,pieceMass,Bool.false_eq_true,ite_false,mul_one] using eq

theorem overlap_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (j s : Fin x.I.clients.card) :
    let B := x.setup h M δ
    clientOverlap δ (encodedGeometry x h M) j s =
      overlap (B.unit (enum x.I.clients j)) B.facilities B.owner (fun p => heft p.2) (enum x.I.clients s) := by
  let B := x.setup h M δ
  let A := pieces (B.unit (enum x.I.clients j)) B.owner (some (enum x.I.clients s))
  have eq := chargeSum_exact x h M δ false ((true,1),j.val,s.val) j rfl A
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) (fun p hp => by
      change (isAssigned (allocationRows (x.view h)) j (packPiece x p) &&
        Poly.natMember (ownerList δ (encodedGeometry x h M) (packPiece x p),s.val)) = true ↔ _
      rw [Bool.and_eq_true,assigned_exact x h M δ j p hp,owned_exact x h M δ hδ s p hp]
      unfold A pieces
      rw [Finset.mem_filter]
      rfl)
  dsimp only
  unfold clientOverlap overlap
  rw [ownerMass_exact x h M δ hδ s]
  apply congrArg (fun q : ℚ => q / _)
  simpa only [pieceMass,Bool.false_eq_true,ite_false,mul_one] using eq

theorem nearBase_exact (x : Instance) (h M δ g p0 L ν : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    let s := (enum x.I.clients j : Fin x.I.n)
    nearBase δ g p0 L ν (encodedGeometry x h M) j =
      (nearObjective (B.unit s) B.facilities B.reps B.unit B.owner (fun p => heft p.2)
        (fun p => (x.I.d s p.1)^2) g p0 L ν).fixed := by
  dsimp only
  rw [nearBase,nearCharge_exact x h M δ hδ j]
  unfold nearObjective
  congr 3
  ext p
  simp [pieces]

theorem farBase_exact (x : Instance) (h M δ g p0 : ℚ) (hδ : 0 ≤ δ) (j s : Fin x.I.clients.card)
    (supplier : Id (Label (Fin x.I.n)) (Fin x.I.n) → ℚ) :
    let B := x.setup h M δ
    farBase δ p0 (encodedGeometry x h M) j s =
      (farObjective B.facilities B.reps B.unit B.owner (fun p => heft p.2)
        (fun p => (x.I.d (enum x.I.clients j) p.1)^2) supplier (enum x.I.clients s) g p0).fixed := by
  dsimp only
  rw [farBase,farCharge_exact x h M δ hδ j s]
  rfl

#print axioms chargeSum_poly
#print axioms nearCharge_exact
#print axioms farCharge_exact
end
end KMeansLP.GridEncoding
