import OpenAIGridStarTables
import GridCoordinateOrder
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

/-- Selecting positional indices and then reading them returns the original filtered list, in order. -/
theorem readSelected {α : Type*} (xs : List α) (test : α → Bool) :
    (((List.range xs.length).filter (fun i => (xs[i]?).any test)).filterMap (fun i => xs[i]?)) =
      xs.filter test := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,List.range_succ_eq_map]
    cases ha : test a <;>
      simp [ha,List.filter_map,List.filterMap_map,Function.comp_def,ih]

/-- Row s of the objective requires exactly the coordinates whose target list contains s. -/
def targetSupport (rows : List (List ℕ)) (s : ℕ) :=
  (List.range rows.length).filter (fun i => Poly.natMember (rows[i]?.getD [],s))

@[fun_prop] theorem targetSupport_poly : Poly (fun v : List (List ℕ) × ℕ => targetSupport v.1 v.2) := by
  unfold targetSupport
  apply Poly.list_filter
  · fun_prop
  · exact Poly.comp Poly.list_indices (g:=fun v : List (List ℕ) × ℕ => v.1) (by fun_prop)

theorem mem_targetSupport (rows : List (List ℕ)) (s i : ℕ) :
    i ∈ targetSupport rows s ↔ ∃ hi : i < rows.length,s ∈ rows[i] := by
  unfold targetSupport
  rw [List.mem_filter,List.mem_range,Poly.natMember_true]
  constructor
  · rintro ⟨hi,hm⟩
    exact ⟨hi,by simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using hm⟩
  · rintro ⟨hi,hm⟩
    exact ⟨hi,by simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using hm⟩

def targetLists (d : StarTables) : List (List ℕ) :=
  d.1.map (fun r => r.2.2) ++ (d.2.1.map (fun r => [r.1.1]) ++ d.2.2.map (fun r => [r.1]))

@[fun_prop] theorem targetLists_poly : Poly targetLists := by
  have join {α β : Type} [Coding α] [Coding β] [Inhabited β] {f g : α → List β}
      (hf : Poly f) (hg : Poly g) : Poly (fun v => f v ++ g v) :=
    Poly.comp (g:=fun v => (f v,g v)) Poly.list_append (Poly.pair hf hg)
  unfold targetLists
  apply join
  · apply Poly.list_map <;> fun_prop
  apply join <;> apply Poly.list_map <;> fun_prop

theorem sparse_read {α : Type*} [LinearOrder α] (E S : Finset α) (sub : S ⊆ E) (fallback : α) :
    (S.sort.map (fun a => E.sort.idxOf a)).map (fun i => E.sort[i]?.getD fallback) = S.sort := by
  rw [List.map_map]
  calc
    _ = S.sort.map id := by
      apply List.map_congr_left
      intro a ha
      have ha' : a ∈ E.sort := by simpa only [Finset.mem_sort] using sub (by simpa only [Finset.mem_sort] using ha)
      have hi := List.idxOf_lt_length_iff.mpr ha'
      simp only [Function.comp_def,List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_idxOf,id_eq]
    _ = S.sort (· ≤ ·) := List.map_id _

#print axioms readSelected
#print axioms targetLists_poly
#print axioms sparse_read
end
end KMeansLP.GridEncoding
