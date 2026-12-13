import OpenAIGridTargetSupports
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE


def selectedIndices (flags : List Bool) :=
  (List.range flags.length).filter (fun i => flags[i]?.getD false)

@[fun_prop] theorem selectedIndices_poly : Poly selectedIndices := by
  unfold selectedIndices
  apply Poly.list_filter <;> fun_prop

theorem selectedIndices_exact {α : Type*} [DecidableEq α] (l : List α) (nd : l.Nodup) (p : α → Bool) :
    selectedIndices (l.map p) = (l.filter p).map (fun a => l.idxOf a) := by
  have en : List.range l.length = l.map (fun a => l.idxOf a) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_range,List.getElem_map]
      exact (nd.idxOf_getElem i (by simpa using hi)).symm
  unfold selectedIndices
  rw [List.length_map,en,List.filter_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro a ha
  have b := List.idxOf_lt_length_iff.mpr ha
  simp [List.getElem?_map,List.getElem?_eq_getElem b,List.getElem_idxOf]

def groupIndices (δ γ : ℚ) (z : GeometryData) (s : ℕ) :=
  selectedIndices (flags s (starTables δ γ z))

@[fun_prop] theorem groupIndices_poly (δ γ : ℚ) : Poly (fun v : GeometryData × ℕ => groupIndices δ γ v.1 v.2) :=
  Poly.comp selectedIndices_poly (Poly.comp flags_poly (Poly.pair (Poly.comp (starsPolynomial δ γ) Poly.fst) Poly.snd))

theorem groupIndices_exact (x : Instance) (h M δ γ : ℚ) (hδ : 0 ≤ δ) (s : Fin x.I.clients.card) :
    let B := x.setup h M δ
    let E := coordinates B.facilities B.reps B.owner
    groupIndices δ γ (encodedGeometry x h M) s =
      (targetSet E (targets B.reps B.unit B.owner) (enum x.I.clients s)).sort.map (fun e => E.sort.idxOf e) := by
  dsimp only
  rw [groupIndices,flags_exact x h M δ γ hδ s,selectedIndices_exact _ (Finset.sort_nodup _ _),orderedFilter]
  rfl

theorem indexedRead {α : Type*} [DecidableEq α] (l : List α) (p : α → Bool) (v : α → ℚ) :
    ((l.filter p).map (fun a => l.idxOf a)).map (fun i => (i,atRat (l.map v) i)) =
      (l.filter p).map (fun a => (l.idxOf a,v a)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  have b := List.idxOf_lt_length_iff.mpr (List.mem_filter.mp ha).1
  simp [atRat,List.getElem?_map,List.getElem?_eq_getElem b,List.getElem_idxOf]

#print axioms groupIndices_exact
end
end KMeansLP.GridEncoding
