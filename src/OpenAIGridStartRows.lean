import OpenAIGridUsedWord
import GridNearestFormula
import InitialSlots
import ClaudeStateLayoutBridge
namespace KMeansLP.GridEncoding
open KMeansNearestPieces KMeansPhysicalGrid KMeansInitialSlots
variable {α : Type} [LinearOrder α]

private theorem prefix_mem (c : α → ℕ) (p : α → ℚ) (a : α) (t : ℕ) (l : List α)
    (ord : l.Pairwise (earlier p)) (ha : a ∈ l) (d : ℕ) :
    (a,t) ∈ pieces (chooseCounts c l d) ↔
      t < c a ∧ ((l.filter fun b => decide (earlier p b a)).map c).sum + t < d := by
  induction l generalizing d with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp ord
    rw [chooseCounts,pieces,Finset.mem_union,Finset.mem_image]
    by_cases h : a = b
    · subst b
      have never : ∀ b ∈ l, ¬ earlier p b a := by
        intro b hb he
        rcases hl b hb with u | ⟨e,s⟩ <;> rcases he with v | ⟨f,w⟩ <;> first | linarith | exact (lt_asymm s w)
      have out : (a,t) ∉ pieces (chooseCounts c l (d-min d (c a))) := by
        intro ht'
        obtain ⟨k,hk,_⟩ := (mem_pieces ..).mp ht'
        have hmem : a ∈ l := by
          rw [←count_labels c l (d-min d (c a))]
          exact List.mem_map.mpr ⟨(a,k),hk,rfl⟩
        exact never a hmem (hl a hmem)
      have empty : ((a::l).filter fun b => decide (earlier p b a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        rcases List.mem_cons.mp hb with rfl | h'
        · simp [earlier]
        · simpa using never b h'
      rw [empty]
      simp [out,lt_min_iff,and_comm]
    · have mem := (List.mem_cons.mp ha).resolve_left h
      rw [ih ht mem,List.filter_cons,ite_eq_left (decide_eq_true (hl _ mem)),List.map_cons,List.sum_cons]
      simp [Ne.symm h]
      omega

theorem witness_iff (F : Finset α) (c : α → ℕ) (d : ℕ) (p : α → ℚ) (a : α) (ha : a ∈ F) (t : Fin d) :
    (a,t) ∈ witness F c d p ↔ t.val < c a ∧ (∑ b ∈ F with earlier p b a, c b) + t.val < d := by
  have ord := stable_price_sort p F.sort F.sortedLT_sort.pairwise
  have mem : a ∈ ordered F p := List.mem_mergeSort.mpr ((Finset.mem_sort (· ≤ ·)).mpr ha)
  have eq := prefix_mem c p a t.val (ordered F p) ord mem d
  have perm : (ordered F p).Perm F.sort := List.mergeSort_perm _ _
  have s := ((perm.filter (fun b => decide (earlier p b a))).map c).sum_eq
  have filt : F.sort.filter (fun b => decide (earlier p b a)) = (F.filter (fun b => earlier p b a)).sort := by
    apply List.SortedLT.eq_of_mem_iff (F.sortedLT_sort.pairwise.filter _).sortedLT (Finset.sortedLT_sort _)
    intro b; simp
  rw [filt, ((Finset.sort_perm_toList _ _).map c).sum_eq,Finset.sum_map_toList] at s
  rw [s] at eq
  rw [witness,Finset.mem_filter]
  change _ ∧ (a,t.val) ∈ pieces (chooseCounts c (ordered F p) d) ↔ _
  rw [eq]
  simp [KMeansInitialSlots.active,ha]
#print axioms witness_iff
end KMeansLP.GridEncoding
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

abbrev CopyData := List ℕ × List ℚ × ℕ
def priorCount (v : CopyData) :=
  ((List.range v.1.length).map fun i =>
    if decide (atRat v.2.1 i < atRat v.2.1 v.2.2) ||
       (decide (atRat v.2.1 i = atRat v.2.1 v.2.2) && decide (i < v.2.2)) then
      v.1[i]?.getD 0 else 0).sum

@[fun_prop] theorem priorCount_poly : Poly priorCount := by
  unfold priorCount
  apply Poly.comp GridRetained.natSum_poly
  apply Poly.list_map
  · unfold atRat; apply Poly.ite <;> fun_prop
  · exact Poly.comp Poly.list_indices (g:=fun v : CopyData => v.1) (by fun_prop)

variable {α : Type} [LinearOrder α]

theorem count_read (F : Finset α) (c : α → ℕ) (i : α) (hi : i ∈ F) :
    (F.sort.map c)[F.sort.idxOf i]?.getD 0 = c i := by
  have b := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hi)
  simp [List.getElem?_map,List.getElem?_eq_getElem b,List.getElem_idxOf]

theorem before_pos (F : Finset α) (a b : α) (ha : a ∈ F) (hb : b ∈ F) :
    F.sort.idxOf a < F.sort.idxOf b ↔ a < b := by
  have less (x y : α) (hx : x ∈ F) (hy : y ∈ F) (e : F.sort.idxOf x < F.sort.idxOf y) : x < y := by
    have i := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hx)
    have j := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hy)
    simpa only [List.getElem_idxOf] using (List.pairwise_iff_getElem.mp F.sortedLT_sort.pairwise _ _ i j e)
  refine ⟨less a b ha hb,fun h => ?_⟩
  rcases lt_trichotomy (F.sort.idxOf a) (F.sort.idxOf b) with u|u|u
  · exact u
  · exact False.elim (h.ne ((same_position F a b ha hb).mp u))
  · exact False.elim (lt_asymm h (less b a hb ha u))

theorem priorCount_exact (F : Finset α) (c : α → ℕ) (p : α → ℚ) (a : α) (ha : a ∈ F) :
    priorCount (F.sort.map c,F.sort.map p,F.sort.idxOf a) =
      ∑ b ∈ F with earlier p b a, c b := by
  rw [priorCount,List.length_map,sorted_positions,List.map_map,Finset.sum_filter,
    ←Finset.sum_map_toList,←((F.sort_perm_toList (· ≤ ·)).map _).sum_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  have hm := (Finset.mem_sort _).mp hb
  simp only [Function.comp_def,readAt F p a ha,readAt F p b hm,count_read F c b hm,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,before_pos F b a hm ha,earlier]

#print axioms priorCount_poly
#print axioms priorCount_exact

end
end KMeansLP.GridEncoding

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansRuntime KMeansRuntime.StateWord KMeansRuntime.Layout

variable {α : Type} [LinearOrder α] {d n : ℕ}

theorem ranked_sort (F : Finset α) :
    F.sort = List.ofFn (fun j => ((rankEquiv F).symm j).val) := by
  apply List.SortedLT.eq_of_mem_iff F.sortedLT_sort
  · apply List.sortedLT_ofFn_iff.mpr
    intro i j h
    exact (F.orderIsoOfFin rfl).strictMono h
  · intro a
    rw [Finset.mem_sort,List.mem_ofFn]
    exact ⟨fun ha => ⟨rankEquiv F ⟨a,ha⟩,by simp⟩,by rintro ⟨j,rfl⟩; exact Subtype.property _⟩

theorem numbered_mem (F : Finset α) (T : Finset (Copy α d)) (h : ∀ u ∈ T, u.1 ∈ F)
    (j : Fin F.card) (t : Fin d) :
    (j,t) ∈ (restrictCopies F T h).map (claudeCopyMap (rankEquiv F) d) ↔
      (((rankEquiv F).symm j).val,t) ∈ T := by
  constructor
  · intro hm
    obtain ⟨⟨a,b⟩,hab,e⟩ := Finset.mem_map.mp hm
    change (rankEquiv F a,b) = (j,t) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [Equiv.symm_apply_apply]
    have m := Finset.mem_map_of_mem (forgetLabel F d) hab
    rw [forget_restrict] at m
    exact m
  · intro hm
    let a := (rankEquiv F).symm j
    have e : (forgetLabel F d) (a,t) ∈ (restrictCopies F T h).map (forgetLabel F d) := by
      rw [forget_restrict]; exact hm
    exact Finset.mem_map.mpr ⟨(a,t),(Finset.mem_map.mp e).elim (fun b hb => (forgetLabel F d).injective hb.2 ▸ hb.1), Prod.ext ((rankEquiv F).apply_symm_apply j) rfl⟩

theorem numbered_word (U : PreparedRun α (Fin n) d) :
    stateWord U.numbered.initial =
    ((U.usedLabelsC.sort.map (fun a => List.ofFn (fun t => decide ((a,t) ∈ U.initial.active)))).flatten ++
      (List.ofFn fun j => (U.usedLabelsC.sort.map
        (fun a => List.ofFn (fun t => decide ((a,t) ∈ U.initial.old j)))).flatten).flatten) := by
  rw [stateWord_eq_layout,stateLayout,List.ofFn_succ,List.flatten_cons,ranked_sort]
  simp only [rowLayout,stateBit,Fin.cases_zero,Fin.cases_succ,List.map_ofFn,Function.comp_def]
  have h (j : Fin U.usedLabelsC.card) (t : Fin d) :
      (j,t) ∈ U.numbered.initial.active ↔
        (((rankEquiv U.usedLabelsC).symm j).val,t) ∈ U.initial.active :=
    numbered_mem _ _ (fun _ hu => Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hu)) _ _
  have g (i : Fin n) (j : Fin U.usedLabelsC.card) (t : Fin d) :
      (j,t) ∈ U.numbered.initial.old i ↔
        (((rankEquiv U.usedLabelsC).symm j).val,t) ∈ U.initial.old i :=
    numbered_mem _ _ (fun _ hu => Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem Prod.fst (U.initial.lineage i hu))) _ _
  simp only [h,g]

#print axioms numbered_word

end
end KMeansLP.GridEncoding

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansRuntime KMeansRuntime.StateWord KMeansRuntime.Layout

abbrev StartData := List ℕ × List ℕ × List (List ℚ)

def activeBits (d : ℕ) (v : List ℕ × List ℕ) :=
  v.2.flatMap fun i => (List.range d).map fun t => decide (t < v.1[i]?.getD 0)

def oldBits (d : ℕ) (v : StartData) :=
  v.2.2.flatMap fun p => v.2.1.flatMap fun i =>
    (List.range d).map fun t => decide (t < v.1[i]?.getD 0) && decide (priorCount (v.1,p,i) + t < d)

def startBits (d : ℕ) (v : StartData) := activeBits d (v.1,v.2.1) ++ oldBits d v

@[fun_prop] theorem startBits_poly (d : ℕ) : Poly (startBits d) := by
  have act : Poly (activeBits d) := by
    unfold activeBits
    apply Poly.list_flatMap
    · apply Poly.list_map <;> fun_prop
    · fun_prop
  have old : Poly (oldBits d) := by
    unfold oldBits
    apply Poly.list_flatMap
    · apply Poly.list_flatMap
      · apply Poly.list_map
        · have prior := Poly.comp priorCount_poly
            (g:=fun v : ((StartData × List ℚ) × ℕ) × ℕ => (v.1.1.1.1,v.1.1.2,v.1.2)) (by fun_prop)
          fun_prop (disch := assumption)
        · fun_prop
      · fun_prop
    · fun_prop
  exact Poly.comp (g:=fun v : StartData => (activeBits d (v.1,v.2.1),oldBits d v)) Poly.list_append (Poly.pair (Poly.comp act (g:=fun v : StartData => (v.1,v.2.1)) (by fun_prop)) old)

theorem map_range_fin {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem <;> simp

variable {α : Type} [LinearOrder α] {d n : ℕ}

def startView (F : Finset α) (c : α → ℕ) (site : α → Fin n) (dist : Fin n → Fin n → ℚ)
    (U : PreparedRun α (Fin n) d) : StartData :=
  (F.sort.map c,U.usedLabelsC.sort.map (fun a => F.sort.idxOf a),
    List.ofFn fun j => F.sort.map (fun a => (dist j (site a))^2))

theorem startBits_exact (F : Finset α) (c : α → ℕ) (site : α → Fin n) (dist : Fin n → Fin n → ℚ)
    (U : PreparedRun α (Fin n) d) (sub : U.usedLabelsC ⊆ F)
    (ha : U.initial.active = KMeansInitialSlots.active F c d)
    (ho : ∀ j, U.initial.old j = KMeansInitialSlots.witness F c d (fun a => (dist j (site a))^2)) :
    startBits d (startView F c site dist U) = stateWord U.numbered.initial := by
  rw [numbered_word]
  simp only [startBits,activeBits,oldBits,startView,List.flatMap_def,List.map_map,List.map_ofFn,
    Function.comp_def,map_range_fin]
  congr 1
  · apply congrArg List.flatten
    apply List.map_congr_left
    intro a h
    have mem := sub ((Finset.mem_sort _).mp h)
    simp [ha,KMeansInitialSlots.active,mem]
  · apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    apply congrArg List.flatten
    apply List.map_congr_left
    intro a h
    have mem := sub ((Finset.mem_sort _).mp h)
    apply congrArg List.ofFn
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [ho,witness_iff _ _ _ _ a mem,count_read F c a mem,priorCount_exact F c _ a mem,
      Bool.and_eq_true,decide_eq_true_eq]

#print axioms startBits_poly
#print axioms startBits_exact

end
end KMeansLP.GridEncoding

