import OpenAIGridStarTables
import GridPlanSelectors

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

private theorem scan_first {α : Type} [LinearOrder α] (S : Finset α) (test : α → Bool) (a : α) :
    ((S.sort.filter test).head?).getD a =
      if h : (S.filter (fun x => test x = true)).Nonempty then (S.filter (fun x => test x = true)).min' h else a := by
  let T := S.filter (fun x => test x = true)
  have he : S.sort.filter test = T.sort := by
    apply List.SortedLT.eq_of_mem_iff (S.sortedLT_sort.pairwise.filter _).sortedLT T.sortedLT_sort
    intro x
    simp only [List.mem_filter,Finset.mem_sort,T,Finset.mem_filter]
  rw [he]
  by_cases hn : T.Nonempty
  · rw [dite_eq_left hn]
    rw [Finset.min'_eq_sorted_zero]
    have hl : 0 < T.sort.length := by simpa only [Finset.length_sort] using Finset.card_pos.mpr hn
    change T.sort.head?.getD a = T.sort[0]
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hl]
    rfl
  · have e := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [dite_eq_right hn,e]
    simp

theorem representative_scan {X : Type} [LinearOrder X] (S : Finset X) (V : X → ℚ) (d : X → X → ℚ)
    (M : ℚ) (j : X) :
    representative S V d M j =
      ((S.sort.filter (fun s => decide (V s ≤ V j ∧ (d s j)^2 ≤ 4*M^2*V j))).head?).getD j := by
  rw [scan_first]
  simp only [decide_eq_true_eq,representative]

def candidate (M : ℚ) (z : GeometryData) (c s : ℕ) :=
  let v := floored z.1
  let d := atPair z.1.2.1.2 s c
  decide (atRat v s ≤ atRat v c) && decide (d*d ≤ 4*(M*M)*atRat v c)

def repOf (M : ℚ) (z : GeometryData) (c : ℕ) :=
  (((idsTrue z.2).filter (fun s => candidate M z c s)).head?).getD c

@[fun_prop] theorem candidate_poly (M : ℚ) :
    Poly (fun v : GeometryData × ℕ × ℕ => candidate M v.1 v.2.1 v.2.2) := by
  unfold candidate atPair atRat
  fun_prop

@[fun_prop] theorem repOf_poly (M : ℚ) : Poly (fun v : GeometryData × ℕ => repOf M v.1 v.2) := by
  let fs := fun v : GeometryData × ℕ => (idsTrue v.1.2).filter (fun s => candidate M v.1 v.2 s)
  have hf : Poly fs := by
    apply Poly.list_filter
    · exact Poly.comp (candidate_poly M) (g:=fun v : (GeometryData × ℕ) × ℕ => (v.1.1,v.1.2,v.2)) (by fun_prop)
    · exact Poly.comp idsTrue_poly (g:=fun v : GeometryData × ℕ => v.1.2) (by fun_prop)
  have eq : (fun v : GeometryData × ℕ => repOf M v.1 v.2) =
      fun v => if (fs v).isEmpty then v.2 else (fs v).head?.getD 0 := by
    funext v
    change (fs v).head?.getD v.2 = _
    cases fs v <;> rfl
  rw [eq]
  exact Poly.ite (Poly.comp Poly.list_empty hf) (by fun_prop) (Poly.list_head_comp 0 hf)

theorem candidate_exact (x : Instance) (h M : ℚ) (c s : Fin x.I.clients.card) :
    candidate M (encodedGeometry x h M) c s =
      decide (x.clipped h (enum x.I.clients s) ≤ x.clipped h (enum x.I.clients c) ∧
        (x.I.d (enum x.I.clients s) (enum x.I.clients c))^2 ≤ 4*M^2*x.clipped h (enum x.I.clients c)) := by
  unfold candidate
  let z := x.view h
  change (decide (atRat (floored z) s ≤ atRat (floored z) c) &&
    decide (atPair z.2.1.2 s c * atPair z.2.1.2 s c ≤ 4*(M*M)*atRat (floored z) c)) = _
  have cost (i : Fin x.I.clients.card) : atRat (floored z) i = x.clipped h (enum x.I.clients i) := by
    change atRat (floored (x.view h)) i = _
    rw [floored_exact]
    simp [atRat]
  rw [cost s,cost c]
  simp only [z,Instance.view,submatrix_enum,atRat,atPair,List.getElem?_ofFn,
    dite_eq_left c.isLt,dite_eq_left s.isLt,Option.getD_some,pow_two,Bool.decide_and]

private theorem scan_map {α β} (l : List α) (f : α → β) (test : β → Bool) (a : α) :
    (((l.map f).filter test).head?).getD (f a) = f (((l.filter (test ∘ f)).head?).getD a) := by
  rw [List.head?_filter,List.find?_map,List.head?_filter]
  cases l.find? (test ∘ f) <;> rfl

private theorem order_sort {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β) (S : Finset α) :
    S.sort.map e = (S.image e).sort := by
  apply List.SortedLT.eq_of_mem_iff
  · rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    exact S.sortedLT_sort.pairwise.imp (fun v => e.strictMono v)
  · exact (S.image e).sortedLT_sort
  · intro s
    simp only [List.mem_map,Finset.mem_sort,Finset.mem_image]

set_option maxHeartbeats 1200000 in
theorem repOf_exact (x : Instance) (h M δ : ℚ) (c : Fin x.I.clients.card) :
    ∃ r : Fin x.I.clients.card,
      repOf M (encodedGeometry x h M) c = r.val ∧
      (enum x.I.clients r : Fin x.I.n) = representative (x.setup h M δ).reps
        (x.setup h M δ).floorCost x.I.d M (enum x.I.clients c) := by
  let S : Finset (Fin x.I.clients.card) := x.repSet h M
  let e := x.I.clients.orderEmbOfFin (k:=x.I.clients.card) rfl
  let V := (x.setup h M δ).floorCost
  let test := fun s => decide (V s ≤ V (e c) ∧ (x.I.d s (e c))^2 ≤ 4*M^2*V (e c))
  let r := ((S.sort.filter (test ∘ e)).head?).getD c
  refine ⟨r,?_,?_⟩
  · unfold repOf
    change (((idsTrue (SparseGraph.ListOperation.setView S)).filter _).head?).getD c.val = _
    rw [ids_sorted]
    exact Eq.trans (scan_map S.sort Fin.val (candidate M (encodedGeometry x h M) c) c) (by
    apply congrArg Fin.val
    have agree : ((candidate M (encodedGeometry x h M) c) ∘ Fin.val) = test ∘ e := by
      funext a
      exact candidate_exact x h M c a
    rw [agree])
  · rw [representative_scan,setup_reps]
    change e r = (((S.image e).sort.filter test).head?).getD (e c)
    rw [←order_sort e S]
    unfold r
    exact Eq.symm (scan_map (α:=Fin x.I.clients.card) (β:=Fin x.I.n) S.sort (fun a => e a) test c)

#print axioms repOf_exact
end
end KMeansLP.GridEncoding
