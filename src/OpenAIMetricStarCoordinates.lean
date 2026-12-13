import OpenAIGridGeometryMachine
import OpenAIMetricQueryGeometry
import GridPieceEnumeration
import StarCoordinates

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
open scoped BigOperators
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder

def outsideBit (δ : ℚ) (z : GeometryData) (c : ℕ) (p : PieceRow) :=
  isAssigned (allocationRows z.1) c p && !Poly.natMember (ownerList δ z p,c)

def massBit (δ : ℚ) (z : GeometryData) (s t : ℕ) (p : PieceRow) :=
  outsideBit δ z s p && Poly.natMember (ownerList δ z p,t)

def deficitData (δ : ℚ) (z : GeometryData) (s : ℕ) :=
  ((pieceList z.1).map (fun p => if outsideBit δ z s p then p.2.2-p.2.1 else 0)).sum

def transportData (δ : ℚ) (z : GeometryData) (s t : ℕ) :=
  ((pieceList z.1).map (fun p => if massBit δ z s t p then p.2.2-p.2.1 else 0)).sum

@[fun_prop] theorem outsideBit_poly (δ : ℚ) :
    Poly (fun v : GeometryData × ℕ × PieceRow => outsideBit δ v.1 v.2.1 v.2.2) := by
  have own : Poly (fun v : GeometryData × ℕ × PieceRow => ownerList δ v.1 v.2.2) :=
    Poly.comp (ownerList_poly δ) (g := fun v : GeometryData × ℕ × PieceRow => (v.1,v.2.2)) (by fun_prop)
  have assigned : Poly (fun v : GeometryData × ℕ × PieceRow => isAssigned (allocationRows v.1.1) v.2.1 v.2.2) := by
    unfold isAssigned atPair atRat
    fun_prop
  unfold outsideBit
  fun_prop (disch := assumption)

@[fun_prop] theorem massBit_poly (δ : ℚ) :
    Poly (fun v : GeometryData × (ℕ × ℕ) × PieceRow => massBit δ v.1 v.2.1.1 v.2.1.2 v.2.2) := by
  have outside : Poly (fun v : GeometryData × (ℕ × ℕ) × PieceRow => outsideBit δ v.1 v.2.1.1 v.2.2) :=
    Poly.comp (outsideBit_poly δ) (g := fun v : GeometryData × (ℕ × ℕ) × PieceRow => (v.1,v.2.1.1,v.2.2)) (by fun_prop)
  have own : Poly (fun v : GeometryData × (ℕ × ℕ) × PieceRow => ownerList δ v.1 v.2.2) :=
    Poly.comp (ownerList_poly δ) (g := fun v : GeometryData × (ℕ × ℕ) × PieceRow => (v.1,v.2.2)) (by fun_prop)
  unfold massBit
  fun_prop (disch := assumption)

@[fun_prop] theorem deficitData_poly (δ : ℚ) : Poly (fun v : GeometryData × ℕ => deficitData δ v.1 v.2) := by
  unfold deficitData
  apply Poly.comp Poly.rat_sum
  apply Poly.list_map
  · have flag := Poly.comp (outsideBit_poly δ) (g:=fun v : (GeometryData × ℕ) × PieceRow => (v.1.1,v.1.2,v.2)) (by fun_prop)
    apply Poly.ite <;> first | exact flag | fun_prop
  · exact Poly.comp pieceList_poly (g := fun v : GeometryData × ℕ => v.1.1) (by fun_prop)

@[fun_prop] theorem transportData_poly (δ : ℚ) : Poly (fun v : GeometryData × (ℕ × ℕ) => transportData δ v.1 v.2.1 v.2.2) := by
  unfold transportData
  apply Poly.comp Poly.rat_sum
  apply Poly.list_map
  · have flag := Poly.comp (massBit_poly δ) (g:=fun v : (GeometryData × (ℕ × ℕ)) × PieceRow => (v.1.1,v.1.2,v.2)) (by fun_prop)
    apply Poly.ite <;> first | exact flag | fun_prop
  · exact Poly.comp pieceList_poly (g := fun v : GeometryData × (ℕ × ℕ) => v.1.1) (by fun_prop)

private theorem packed (x : Instance) (h : ℚ) {p : OrdPiece x} (hp : p ∈ ordPieces x) :
    packPiece x p ∈ pieceList (x.view h) := by
  rw [←pack_ord]
  exact List.mem_map.mpr ⟨p,hp,rfl⟩

theorem assigned_exact (x : Instance) (h M δ : ℚ) (s : Fin x.I.clients.card) (p : OrdPiece x) (hp : p ∈ ordPieces x) :
    isAssigned (allocationRows (x.view h)) s (packPiece x p) = true ↔ origPiece x p ∈ (x.setup h M δ).unit (enum x.I.clients s) := by
  have fac : origPiece x p ∈ (x.setup h M δ).facilities := by
    rw [←labels]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
  let c := (enum x.I.clients s : Fin x.I.n)
  let B := x.setup h M δ
  have u : B.unit c = B.facilities.filter (fun z => z.2.2 ≤ x.values c z.1) := rfl
  change _ ↔ origPiece x p ∈ B.unit c
  rw [u,Finset.mem_filter,and_iff_right fac]
  rcases p with ⟨i,lo,hi⟩
  simp only [isAssigned,packPiece,allocationRows_exact,atPair,atRat,List.getElem?_ofFn,
    dite_eq_left i.isLt,dite_eq_left s.isLt,Option.getD_some,decide_eq_true_eq]
  rfl

theorem owned_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (s : Fin x.I.clients.card) (p : OrdPiece x) (hp : p ∈ ordPieces x) :
    Poly.natMember (ownerList δ (encodedGeometry x h M) (packPiece x p),s.val) = true ↔
      (x.setup h M δ).owner (origPiece x p) = some (enum x.I.clients s) := by
  rcases p with ⟨i,lo,hi⟩
  obtain ⟨owner,ho,ht⟩ := owner_exact x h M δ hδ i lo hi (packed x h hp)
  rw [Poly.natMember_true]
  change s.val ∈ ownerList δ (encodedGeometry x h M) (i.val,lo,hi) ↔ _
  rw [ho]
  change _ ↔ (x.setup h M δ).owner ((enum x.F i : Fin x.I.n),lo,hi) = some _
  rw [ht]
  cases owner with
  | none => simp
  | some t =>
    simp only [Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,Option.map_some,Option.some.injEq,Fin.val_inj]
    exact ⟨fun e => e ▸ rfl,fun e => ((enum x.I.clients).injective (Subtype.ext e)).symm⟩

theorem outside_exact (x : Instance) (h M δ : ℚ) (hδ : 0≤δ) (s : Fin x.I.clients.card) (p : OrdPiece x) (hp : p ∈ ordPieces x) :
    outsideBit δ (encodedGeometry x h M) s (packPiece x p) = true ↔
      origPiece x p ∈ outside (x.setup h M δ).unit (x.setup h M δ).owner (enum x.I.clients s) := by
  have ha := assigned_exact x h M δ s p hp
  have ho := owned_exact x h M δ hδ s p hp
  change (_ && !_) = true ↔ _
  simp only [Bool.and_eq_true,Bool.not_eq_true',outside,Finset.mem_filter]
  exact and_congr ha ((Bool.eq_false_iff.trans (not_congr ho)))

theorem deficitData_exact (x : Instance) (h M δ : ℚ) (hδ : 0≤δ) (s : Fin x.I.clients.card) :
    deficitData δ (encodedGeometry x h M) s = deficit (x.setup h M δ).unit (x.setup h M δ).owner
      (fun p => heft p.2) (enum x.I.clients s) := by
  let B := x.setup h M δ
  let j := (enum x.I.clients s : Fin x.I.n)
  let U := outside B.unit B.owner j
  have sub : U ⊆ B.facilities := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have eq := sum_pieces x h M δ (fun p => if outsideBit δ (encodedGeometry x h M) s p then p.2.2-p.2.1 else 0)
    (fun p => if p ∈ U then heft p.2 else 0) (fun p hp => by
      rw [if_congr (outside_exact x h M δ hδ s p hp) rfl rfl]
      rfl)
  change _ = ∑ p ∈ U, heft p.2
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub] at eq
  exact eq

theorem transportData_exact (x : Instance) (h M δ : ℚ) (hδ : 0≤δ) (s t : Fin x.I.clients.card) :
    transportData δ (encodedGeometry x h M) s t = wt (x.setup h M δ).unit (x.setup h M δ).owner
      (fun p => heft p.2) 0 (.transport (enum x.I.clients s) (enum x.I.clients t)) := by
  let B := x.setup h M δ
  let U := pieces (outside B.unit B.owner (enum x.I.clients s)) B.owner (some (enum x.I.clients t))
  have sub : U ⊆ B.facilities := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have eq := sum_pieces x h M δ (fun p => if massBit δ (encodedGeometry x h M) s t p then p.2.2-p.2.1 else 0)
    (fun p => if p ∈ U then heft p.2 else 0) (fun p hp => by
      have agree : massBit δ (encodedGeometry x h M) s t (packPiece x p) = true ↔ origPiece x p ∈ U := by
        simp only [massBit,Bool.and_eq_true,pieces,U,Finset.mem_filter]
        exact and_congr (outside_exact x h M δ hδ s p hp) (owned_exact x h M δ hδ t p hp)
      rw [if_congr agree rfl rfl]
      rfl)
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub] at eq
  exact eq

#print axioms deficitData_exact
#print axioms transportData_exact
end
end KMeansLP.GridEncoding
