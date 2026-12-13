import OpenAIGridCountWord
import OpenAIGridHandoffCounts
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective KMeansGridPrecision

def getAmount (s : ℕ) (r : CountRow) :=
  ((r.2.2.filter (fun t => decide (t.1=s))).map Prod.snd).head?.getD 0

def activationRows (z : GeometryData) (rs : List CountRow) :=
  (List.range z.2.length).map fun s => rs.map (getAmount (siteTag z s).2)

@[fun_prop] theorem getAmount_poly : Poly (fun v : ℕ × CountRow => getAmount v.1 v.2) := by
  unfold getAmount
  apply Poly.list_head_comp
  apply Poly.list_map
  · fun_prop
  · apply Poly.list_filter <;> fun_prop

@[fun_prop] theorem activationRows_poly :
    Poly (fun v : GeometryData × List CountRow => activationRows v.1 v.2) := by
  unfold activationRows
  apply Poly.list_map
  · have st := Poly.comp siteTag_poly (g:=fun v : ((GeometryData × List CountRow) × ℕ) × CountRow =>
      (v.1.1.1,v.1.2)) (by fun_prop)
    apply Poly.list_map
    · exact Poly.comp getAmount_poly (Poly.pair (Poly.comp Poly.snd st) Poly.snd)
    · fun_prop
  · exact Poly.comp Poly.list_indices (g:=fun v : GeometryData × List CountRow => v.1.2) (by fun_prop)

theorem read_amount {n} (s : Fin n) (l : List (Fin n)) (f : Fin n → ℕ) :
    (((l.map (fun t => (t.val,f t))).filter (fun t => decide (t.1=s.val))).map Prod.snd).head?.getD 0 =
      if s ∈ l then f s else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : i=s
    · subst i; simp
    · simpa [List.filter_cons,h,Ne.symm h,Fin.val_inj] using ih

theorem at_row {α : Type} {n} (D : α → Finset (Fin n)) (a : Counts α (Fin n)) (i : α) (s : Fin n)
    (off : s ∉ D i → a.activation i s = 0) : getAmount s.val (rowAt D a i) = a.activation i s := by
  dsimp only [getAmount,rowAt]
  simp only [read_amount,Finset.mem_sort]
  split
  · rfl
  · exact (off (by assumption)).symm

theorem rows_exact (x : Instance) (h M : ℚ) {α : Type} [LinearOrder α]
    (E : Finset α) (D : α → Finset (Fin x.I.n)) (a : Counts α (Fin x.I.n))
    (off : ∀ i ∈ E,∀ s ∉ D i,a.activation i s = 0) :
    activationRows (encodedGeometry x h M) (tableCode E D a) = columnCounts x E a.activation := by
  apply List.ext_getElem
  · simp [activationRows,columnCounts,encodedGeometry,SparseGraph.ListOperation.setView]
    rfl
  · intro j _ hj
    have hj' : j < x.I.clients.card := by simpa [columnCounts] using hj
    simp only [activationRows,columnCounts,tableCode,List.getElem_map,List.getElem_range,List.getElem_ofFn,List.map_map]
    rw [siteTag_exact x h M ⟨j,hj'⟩]
    apply List.map_congr_left
    intro i hi
    exact at_row D a i (enum x.I.clients ⟨j,hj'⟩) (off i ((Finset.mem_sort _).mp hi) _)

#print axioms activationRows_poly
#print axioms rows_exact
end
end KMeansLP.GridEncoding
