import OpenAIGridTransfer
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansGridPrecision

def allCosts (z : GeometryData) (j : ℕ) := (pieceList z.1).map (directPrice z j)
def allocated (z : GeometryData) (j : ℕ) := (pieceList z.1).map (isAssigned (allocationRows z.1) j)
def splitMask (free : Bool) (v : List Bool × List Bool) :=
  (v.1.zip v.2).map fun a => a.1 && (if free then a.2 else !a.2)

@[fun_prop] theorem allCosts_poly : Poly (fun v : GeometryData × ℕ => allCosts v.1 v.2) := by
  unfold allCosts
  apply Poly.list_map
  · unfold directPrice atPair atRat; fun_prop
  · fun_prop

@[fun_prop] theorem allocated_poly : Poly (fun v : GeometryData × ℕ => allocated v.1 v.2) := by
  unfold allocated
  apply Poly.list_map
  · unfold isAssigned atPair atRat; fun_prop
  · fun_prop

@[fun_prop] theorem splitMask_poly (b : Bool) : Poly (splitMask b) := by
  unfold splitMask
  apply Poly.list_map <;> fun_prop

theorem allCosts_exact (x : Instance) (h M δ : ℚ) (j : Fin x.I.clients.card) :
    allCosts (encodedGeometry x h M) j =
      (x.setup h M δ).facilities.sort.map (fun p => (x.I.d (enum x.I.clients j) p.1)^2) := by
  change (pieceList (x.view h)).map _ = _
  rw [←pack_ord,←ordered_labels x h M δ,List.map_map,List.map_map]
  apply List.map_congr_left
  intro p _
  change atPair (x.view h).2.1.1 j p.1 * atPair (x.view h).2.1.1 j p.1 = _
  dsimp only [Function.comp_def]
  rw [distCF x h j p.1,pow_two]; rfl

theorem allocated_exact (x : Instance) (h M δ : ℚ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    allocated (encodedGeometry x h M) j =
      B.facilities.sort.map (fun p => decide (p ∈ B.unit (enum x.I.clients j))) := by
  dsimp only
  change (pieceList (x.view h)).map _ = _
  rw [←pack_ord,←ordered_labels x h M δ,List.map_map,List.map_map]
  apply List.map_congr_left
  intro p hp
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply,Function.comp_apply,decide_eq_true_eq]
  exact assigned_exact x h M δ j p hp

theorem alignRows {α β γ : Type} (ls : List α) (f : α → β) (g : α → γ) :
    (ls.map f).zip (ls.map g) = ls.map (fun a => (f a,g a)) := by induction ls <;> simp_all

def nominalPieces {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (z : GeometryData) :=
  scatter (pieceMask P.δ z) ((stageCounts P z).map (fun r => r.2.1))

@[fun_prop] theorem nominalPieces_poly {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) : Poly (nominalPieces P) := by
  have hn : Poly (fun z => (stageCounts P z).map (fun r => r.2.1)) := by
    apply Poly.list_map
    · fun_prop
    · exact stageCounts_poly P
  have t := Poly.comp scatter_poly (Poly.pair (pieceMask_poly P.δ) hn)
  exact t

theorem nominalPieces_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    let B := x.setup h P.M P.δ
    let a := trueCounts x P
    nominalPieces P (encodedGeometry x h P.M) = B.facilities.sort.map
      (fun p => if B.owner p = none then a.nominal (.direct p) else 0) := by
  let B := x.setup h P.M P.δ
  let a := trueCounts x P
  let a' : Counts (Id (Label (Fin x.I.n)) (Fin x.I.n)) (Fin x.I.n) := ⟨a.nominal,a.nominal,a.activation⟩
  dsimp only
  rw [nominalPieces,stageCounts_exact,pieceMask_exact x h P.M P.δ P.delta.1.le]
  have hw := direct_scatter B.facilities B.reps B.owner (canonicalTargets B.reps B.unit B.owner) a'
  simp only [tableCode,List.map_map,Function.comp_def,rowAt] at hw ⊢
  exact hw

#print axioms nominalPieces_exact
#print axioms allCosts_exact
end
end KMeansLP.GridEncoding
