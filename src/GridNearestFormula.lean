import NearestPieces

namespace KMeansNearestPieces
open KMeansNearestGrid
open scoped BigOperators
variable {ι : Type*} [LinearOrder ι]

def earlier (price : ι → ℚ) (a b : ι) := price a < price b ∨ price a = price b ∧ a < b
instance (price : ι → ℚ) (a b : ι) : Decidable (earlier price a b) := by unfold earlier; infer_instance

private theorem earlier_asymm (p : ι → ℚ) {a b} (h : earlier p a b) : ¬ earlier p b a := by
  rintro (v | ⟨eq,lt⟩) <;> rcases h with u | ⟨e,s⟩ <;> first | linarith | exact (lt_asymm lt s)

theorem stable_price_sort (p : ι → ℚ) (l : List ι) (h : l.Pairwise (· < ·)) :
    (l.mergeSort (fun a b => decide (p a ≤ p b))).Pairwise (earlier p) := by
  let le := fun a b => decide (p a ≤ p b)
  have tr : ∀ a b c, le a b → le b c → le a c := fun _ _ _ a b => decide_eq_true (le_trans (of_decide_eq_true a) (of_decide_eq_true b))
  have tot : ∀ a b, le a b || le b a := by intro a b; simpa [le] using le_total (p a) (p b)
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨pre,post,whole,tail,early⟩ := List.mergeSort_cons tr tot a l
    have order := ih h.tail
    change (l.mergeSort le).Pairwise _ at order
    rw [tail,List.pairwise_append] at order
    have orig := List.pairwise_mergeSort tr tot (a::l)
    rw [whole,List.pairwise_append] at orig
    change ((a::l).mergeSort le).Pairwise _
    rw [whole,List.pairwise_append,List.pairwise_cons]
    refine ⟨order.1,⟨?_,order.2.1⟩,?_⟩
    · intro b hb
      have priceLe : p a ≤ p b := of_decide_eq_true ((List.pairwise_cons.mp orig.2.1).1 b hb)
      have mem : b ∈ l := List.mem_mergeSort.mp (tail ▸ List.mem_append_right pre hb)
      exact priceLe.lt_or_eq.imp_right (fun eq => ⟨eq,(List.pairwise_cons.mp h).1 b mem⟩)
    · intro b hb c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl (lt_of_not_ge (fun bad => by simpa [le,bad] using early b hb))
      · exact order.2.2 b hb c hc

private theorem fill_at (cap : ι → ℚ) (pre post : List ι) (i : ι) (t : ℚ)
    (ht : 0 ≤ t) (hn : i ∉ pre) (hc : ∀ a ∈ pre, 0 ≤ cap a) :
    (fill cap (pre ++ i :: post) t).lookup i =
      some (min (cap i) (max 0 (t-(pre.map cap).sum))) := by
  induction pre generalizing t with
  | nil => simp [fill,max_eq_right ht,min_comm]
  | cons a pre ih =>
    have ne : a ≠ i := fun e => hn (e ▸ List.mem_cons_self)
    have ca := hc a List.mem_cons_self
    have cs : 0 ≤ (pre.map cap).sum :=
      List.sum_nonneg fun q h => by obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h; exact hc j (List.mem_cons_of_mem _ hj)
    simp only [List.cons_append,fill,List.lookup_cons,beq_eq_false_iff_ne.mpr ne.symm,List.map_cons,List.sum_cons]
    rw [ih _ (sub_nonneg.mpr (min_le_left _ _)) (fun e => hn (List.mem_cons_of_mem _ e))
      (fun j hj => hc j (List.mem_cons_of_mem _ hj))]
    rcases le_total t (cap a) with h | h
    · rw [min_eq_left h,sub_self,max_eq_left (by linarith),max_eq_left (by linarith)]
    · rw [min_eq_right h]; simp only [sub_sub]

/-- Stable greedy allocation equals a prefix sum ordered by squared cost with ties broken by site. -/
theorem value_formula (F : Finset ι) (cap price : ι → ℚ) (i : ι) (hi : i ∈ F)
    (hc : ∀ j ∈ F, 0 ≤ cap j) :
    value F cap price i = min (cap i)
      (max 0 (1-∑ j ∈ F with earlier price j i, cap j)) := by
  classical
  let l := F.sort (· ≤ ·)
  let s := l.mergeSort (fun a b => decide (price a ≤ price b))
  have pair : s.Pairwise (earlier price) := stable_price_sort price l F.sortedLT_sort.pairwise
  have smem (a : ι) : a ∈ s ↔ a ∈ F := List.mem_mergeSort.trans (Finset.mem_sort _)
  obtain ⟨pre,post,split⟩ := List.append_of_mem ((smem i).mpr hi)
  rw [split,List.pairwise_append] at pair
  have be (a) (ha : a ∈ pre) := pair.2.2 a ha i List.mem_cons_self
  have af (a) (ha : a ∈ post) := (List.pairwise_cons.mp pair.2.1).1 a ha
  have irr : ¬ earlier price i i := by simp [earlier]
  have keep : s.filter (fun j => decide (earlier price j i)) = pre := by
    rw [split,List.filter_append,List.filter_eq_self.mpr (fun a ha => decide_eq_true (be a ha))]
    have none : (i::post).filter (fun j => decide (earlier price j i)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · simpa using irr
      · simpa using earlier_asymm price (af a h)
    rw [none,List.append_nil]
  have mass : (pre.map cap).sum = ∑ j ∈ F with earlier price j i, cap j := by
    let pred := fun a => decide (earlier price a i)
    have perm : s.Perm F.toList := (List.mergeSort_perm _ _).trans (F.sort_perm_toList _)
    rw [←keep]
    calc
      _ = ((F.toList.filter pred).map cap).sum := ((perm.filter pred).map cap).sum_eq
      _ = _ := by
        have hp : (F.toList.filter pred).Perm (F.filter (fun j => earlier price j i)).toList := by
          apply (List.perm_ext_iff_of_nodup (F.nodup_toList.filter _) (Finset.nodup_toList _)).mpr
          intro j
          simp [pred]
        exact ((hp.map cap).sum_eq).trans (Finset.sum_map_toList _ _)
  change ((fill cap s 1).lookup i).getD 0 = _
  rw [split,fill_at cap pre post i 1 (by norm_num) (fun h => irr (be i h))
    (fun a ha => hc a ((smem a).mp (split ▸ List.mem_append_left _ ha))),mass]
  rfl

#print axioms value_formula
end KMeansNearestPieces
