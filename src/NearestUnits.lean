import Mathlib.Tactic

/-! Exact least-cost assignment of a rational unit to opened facilities.
Choose capacities in nondecreasing order of squared assignment cost. -/
namespace KMeansNearestGrid

variable {ι : Type*}

def fill (cap : ι → ℚ) : List ι → ℚ → List (ι × ℚ)
  | [], _ => []
  | i :: rest, target =>
    let used := min target (cap i)
    (i,used) :: fill cap rest (target-used)

def bill (cost : ι → ℚ) (alloc : List (ι × ℚ)) :=
  (alloc.map fun p => cost p.1*p.2).sum

theorem labels (cap : ι → ℚ) (l : List ι) (target : ℚ) :
    (fill cap l target).map Prod.fst = l := by
  induction l generalizing target with
  | nil => rfl
  | cons i l ih => simp [fill,ih]

theorem feasible (cap : ι → ℚ) (l : List ι) (target : ℚ) (ht : 0 ≤ target)
    (hc : ∀ i ∈ l, 0 ≤ cap i) :
    (∀ p ∈ fill cap l target, 0 ≤ p.2 ∧ p.2 ≤ cap p.1) ∧
    ((fill cap l target).map Prod.snd).sum = min target (l.map cap).sum := by
  induction l generalizing target with
  | nil => simp [fill,ht]
  | cons i l ih =>
    let m := min target (cap i)
    have hm : 0 ≤ m := le_min ht (hc i (by simp))
    have remn : 0 ≤ target-m := sub_nonneg.mpr (min_le_left _ _)
    obtain ⟨bf,mf⟩ := ih (target-m) remn (fun j hj => hc j (by simp [hj]))
    have nonneg : 0 ≤ (l.map cap).sum := by
      exact List.sum_nonneg fun q hq => by
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
        exact hc j (by simp [hj])
    change (∀ z ∈ (i,m) :: fill cap l (target-m), _) ∧ _
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with he|he
      · subst p
        exact ⟨hm,min_le_right _ _⟩
      · exact bf p he
    · change m + ((fill cap l (target-m)).map Prod.snd).sum =
        min target (cap i+(l.map cap).sum)
      rw [mf]
      unfold m
      rcases le_total target (cap i) with h|h
      · simp [min_eq_left h,min_eq_left (show target ≤ cap i+(l.map cap).sum by linarith),nonneg]
      · rw [min_eq_right h]
        by_cases c : target-cap i ≤ (l.map cap).sum
        · rw [min_eq_left c, min_eq_left (by linarith)]
          ring
        · rw [min_eq_right (le_of_not_ge c), min_eq_right (by linarith)]

/-- Greedy is optimal even against a comparator offering more mass than
requested. The base term charges the excess at the lowest permitted price. -/
theorem optimal (cap price offer : ι → ℚ) (l : List ι)
    (sorted : l.Pairwise (fun i j => price i ≤ price j))
    (bounds : ∀ i ∈ l, 0 ≤ offer i ∧ offer i ≤ cap i)
    (base target : ℚ) (floor : ∀ i ∈ l, base ≤ price i)
    (ht : 0 ≤ target) (suff : target ≤ (l.map offer).sum) :
    bill price (fill cap l target) + base*((l.map offer).sum-target) ≤
      (l.map fun i => price i*offer i).sum := by
  induction l generalizing base target with
  | nil => simp at suff; have hz : target = 0 := le_antisymm suff ht; simp [fill,bill,hz]
  | cons i l ih =>
    obtain ⟨first,ordered⟩ := List.pairwise_cons.mp sorted
    let m := min target (cap i)
    have hi := bounds i (by simp)
    have restBound := fun j (hj : j ∈ l) => bounds j (by simp [hj])
    have restPos : 0 ≤ (l.map offer).sum := by
      exact List.sum_nonneg fun v hv => by
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
        exact (restBound j hj).1
    have rpos : 0 ≤ target-m := sub_nonneg.mpr (min_le_left _ _)
    have enough : target-m ≤ (l.map offer).sum := by
      simp only [List.map_cons, List.sum_cons] at suff
      dsimp [m]
      by_cases h : target ≤ cap i
      · simp [min_eq_left h,restPos]
      · rw [min_eq_right (le_of_not_ge h)]
        linarith only [suff,hi.2]
    have recb := ih ordered restBound (price i) (target-m) first rpos enough
    have baseLe := floor i (by simp)
    simp only [List.map_cons,List.sum_cons] at suff ⊢
    change price i*m + bill price (fill cap l (target-m)) +
      base*(offer i+(l.map offer).sum-target) ≤ _
    have gap := mul_nonneg (sub_nonneg.mpr baseLe) (sub_nonneg.mpr suff)
    linarith only [recb,gap]

def cheapest (cap price : ι → ℚ) (l : List ι) (target : ℚ) : List (ι × ℚ) :=
  fill cap (l.mergeSort (fun i j => decide (price i ≤ price j))) target

theorem nearest_unit (cap price : ι → ℚ) (l : List ι)
    (hc : ∀ i ∈ l, 0 ≤ cap i) (total : 1 ≤ (l.map cap).sum)
    (hprice : ∀ i ∈ l, 0 ≤ price i) :
    let a := cheapest cap price l 1
    (a.map Prod.fst).Perm l ∧
    (∀ p ∈ a, 0 ≤ p.2 ∧ p.2 ≤ cap p.1) ∧ (a.map Prod.snd).sum = 1 ∧
    ∀ offer : ι → ℚ, (∀ i ∈ l, 0 ≤ offer i ∧ offer i ≤ cap i) →
      1 ≤ (l.map offer).sum → bill price a ≤ (l.map fun i => price i*offer i).sum := by
  let pred := fun i j => decide (price i ≤ price j)
  let ordered := l.mergeSort pred
  have perm : ordered.Perm l := List.mergeSort_perm _ _
  have orderedPrice : ordered.Pairwise (fun i j => price i ≤ price j) := by
    have tr (a b c : ι) (ab : pred a b = true) (bc : pred b c = true) : pred a c = true := by
      simp only [pred,decide_eq_true_eq] at ab bc ⊢
      exact ab.trans bc
    have tot (a b : ι) : pred a b = true ∨ pred b a = true := by
      simp only [pred,decide_eq_true_eq]
      exact le_total _ _
    have h := List.pairwise_mergeSort (le := pred) tr (fun a b => by simpa using tot a b) l
    simpa [ordered,pred] using h
  have ordCap := fun i (hi : i ∈ ordered) => hc i (perm.mem_iff.mp hi)
  obtain ⟨b,mass⟩ := feasible cap ordered 1 (by norm_num) ordCap
  rw [(perm.map cap).sum_eq, min_eq_left total] at mass
  refine ⟨(by simpa only [cheapest,labels] using perm),b,mass,?_⟩
  intro o hcap enough
  have ho : 1 ≤ (ordered.map o).sum := (perm.map o).sum_eq.symm ▸ enough
  have h := optimal cap price o ordered orderedPrice
    (fun i hi => hcap i (perm.mem_iff.mp hi)) 0 1 (fun i hi => hprice i (perm.mem_iff.mp hi))
    (by norm_num) ho
  simpa only [cheapest,ordered,pred,zero_mul,add_zero,(perm.map (fun i => price i*o i)).sum_eq] using h

open scoped BigOperators
variable [LinearOrder ι]

/-- Computed assignment cost on a finite facility restriction. The first
sort gives a fixed tie order on the facility indices. -/
def unitCost (F : Finset ι) (cap price : ι → ℚ) : ℚ :=
  bill price (cheapest cap price (F.sort (· ≤ ·)) 1)

private theorem sort_sum (F : Finset ι) (v : ι → ℚ) :
    ((F.sort (· ≤ ·)).map v).sum = ∑ i ∈ F, v i :=
  ((F.sort_perm_toList _).map v).sum_eq.trans (Finset.sum_map_toList _ _)

theorem unit_le_offer (F : Finset ι) (cap price v : ι → ℚ)
    (bounds : ∀ i ∈ F, 0 ≤ v i ∧ v i ≤ cap i)
    (hprice : ∀ i ∈ F, 0 ≤ price i) (enough : 1 ≤ ∑ i ∈ F, v i) :
    unitCost F cap price ≤ ∑ i ∈ F, price i*v i := by
  have capTotal : 1 ≤ ∑ i ∈ F, cap i :=
    enough.trans (Finset.sum_le_sum fun i hi => (bounds i hi).2)
  obtain ⟨_,_,_,best⟩ := nearest_unit cap price (F.sort (· ≤ ·))
    (fun i hi => (bounds i ((Finset.mem_sort _).mp hi)).1.trans (bounds i ((Finset.mem_sort _).mp hi)).2)
    (by simpa only [sort_sum] using capTotal) (fun i hi => hprice i ((Finset.mem_sort _).mp hi))
  have h := best v (fun i hi => bounds i ((Finset.mem_sort _).mp hi))
    (by simpa only [sort_sum] using enough)
  simpa only [unitCost,sort_sum] using h

/-- The near-client fill step of (GP.29) computed from the actual output
capacities. A full backup unit at cost at most L permits a partial assignment
to be topped up by exactly its positive shortfall. No disjointness between
the partial assignment and backup facilities is assumed. -/
theorem fill_shortfall (F H : Finset ι) (cap price v : ι → ℚ) (L : ℚ)
    (within : H ⊆ F) (bounds : ∀ i ∈ F, 0 ≤ v i ∧ v i ≤ cap i)
    (hprice : ∀ i ∈ F, 0 ≤ price i) (cheap : ∀ i ∈ H, price i ≤ L)
    (backup : 1 ≤ ∑ i ∈ H, cap i) :
    unitCost F cap price ≤ (∑ i ∈ F, price i*v i) + L*max (1-∑ i ∈ F,v i) 0 := by
  let r := 1-∑ i ∈ F, v i
  by_cases full : 1 ≤ ∑ i ∈ F, v i
  · rw [max_eq_right (sub_nonpos.mpr full),mul_zero,add_zero]
    exact unit_le_offer F cap price v bounds hprice full
  have hr : 0 < r := sub_pos.mpr (lt_of_not_ge full)
  let room := ∑ i ∈ H, (cap i-v i)
  have size : r ≤ room := by
    have le := Finset.sum_le_sum_of_subset_of_nonneg within (fun i hi _ => (bounds i hi).1)
    dsimp [r,room]
    rw [Finset.sum_sub_distrib]
    linarith
  have roomPos := hr.trans_le size
  let frac := r/room
  have hf : 0 ≤ frac := div_nonneg hr.le roomPos.le
  have hf1 : frac ≤ 1 := (div_le_one roomPos).mpr size
  let extra := fun i => if i ∈ H then frac*(cap i-v i) else 0
  have extraBounds (i : ι) (hi : i ∈ F) : 0 ≤ extra i ∧ extra i ≤ cap i-v i := by
    have gap := sub_nonneg.mpr (bounds i hi).2
    by_cases h : i ∈ H
    · simpa only [extra,if_pos h] using And.intro (mul_nonneg hf gap)
        ((mul_le_mul_of_nonneg_right hf1 gap).trans_eq (one_mul _))
    · simp [extra,h,gap]
  have restrict_sum (f : ι → ℚ) :
      (∑ i ∈ F, if i ∈ H then f i else 0) = ∑ i ∈ H, f i := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨within h,h⟩⟩
  have added : (∑ i ∈ F, extra i) = r := by
    dsimp only [extra]
    rw [restrict_sum,← Finset.mul_sum]
    change r/room*room = r
    field_simp
  have cost : (∑ i ∈ F, price i*(v i+extra i)) ≤ (∑ i ∈ F, price i*v i) + L*r := by
    simp only [mul_add,Finset.sum_add_distrib,add_le_add_iff_left]
    rw [← added,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : i ∈ H
    · exact mul_le_mul_of_nonneg_right (cheap i h) (extraBounds i hi).1
    · simp [extra,h]
  have total : 1 ≤ ∑ i ∈ F, (v i+extra i) := by
    rw [Finset.sum_add_distrib,added]
    dsimp [r]; linarith
  have offer := unit_le_offer F cap price (fun i => v i+extra i) (fun i hi =>
    ⟨add_nonneg (bounds i hi).1 (extraBounds i hi).1, by change v i + extra i ≤ cap i; linarith only [(extraBounds i hi).2]⟩) hprice total
  rw [max_eq_left hr.le]
  exact offer.trans cost

/-- Convert the true shortest-unit cost to the quadratic shortfall estimator
used for near clients in Stage B. -/
theorem near_estimator (F H : Finset ι) (cap price v : ι → ℚ) (L ν : ℚ)
    (within : H ⊆ F) (bounds : ∀ i ∈ F, 0 ≤ v i ∧ v i ≤ cap i)
    (hprice : ∀ i ∈ F, 0 ≤ price i) (cheap : ∀ i ∈ H, price i ≤ L)
    (backup : 1 ≤ ∑ i ∈ H, cap i) (hL : 0 ≤ L) (hν : 0 < ν) :
    unitCost F cap price ≤ (∑ i ∈ F, price i*v i) +
      L*((1-∑ i ∈ F,v i)^2/(4*ν)+ν) := by
  let r := 1-∑ i ∈ F,v i
  have h : max r 0 ≤ r^2/(4*ν)+ν := by
    apply max_le
    · apply (sub_le_iff_le_add).mp
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [sq_nonneg (r-2*ν)]
    · positivity
  exact (fill_shortfall F H cap price v L within bounds hprice cheap backup).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left h hL) _)

/-- The far-client assignment in GP.29 splits one unit among supplier
groups. Each required group mass is drawn proportionally from the actual
available pieces. The distinguished own bundle is paid at its actual cost. -/
theorem far_estimator {κ : Type*} [DecidableEq κ] (F : Finset ι) (G : Finset κ)
    (owner : ι → κ) (own : κ) (cap price : ι → ℚ) (need ceiling : κ → ℚ)
    (maps : ∀ i ∈ F, owner i ∈ G) (hc : ∀ i ∈ F, 0 ≤ cap i)
    (hp : ∀ i ∈ F, 0 ≤ price i) (hneed : ∀ k ∈ G, 0 ≤ need k)
    (enough : ∀ k ∈ G, need k ≤ ∑ i ∈ F.filter (fun i => owner i=k), cap i)
    (one : ∑ k ∈ G, need k = 1)
    (priced : ∀ i ∈ F, owner i ≠ own → price i ≤ ceiling (owner i)) :
    unitCost F cap price ≤ ∑ k ∈ G, if k=own then
      (∑ i ∈ F.filter (fun i => owner i=k), price i*cap i) else ceiling k*need k := by
  let members := fun k => F.filter (fun i => owner i=k)
  let supply := fun k => ∑ i ∈ members k,cap i
  let frac := fun k => if supply k=0 then 0 else need k / supply k
  let v := fun i => frac (owner i)*cap i
  have supplyPos (k : κ) : 0 ≤ supply k := Finset.sum_nonneg fun i hi => hc i (Finset.mem_filter.mp hi).1
  have valid (k : κ) (hk : k ∈ G) : 0 ≤ frac k ∧ frac k ≤ 1 ∧ frac k*supply k = need k := by
    by_cases zero : supply k=0
    · have h := enough k hk
      change need k ≤ supply k at h
      rw [zero] at h
      have z := le_antisymm h (hneed k hk)
      simp [frac,zero,z]
    · have pos := lt_of_le_of_ne (supplyPos k) (Ne.symm zero)
      simp only [frac,if_neg zero]
      exact ⟨div_nonneg (hneed k hk) pos.le,(div_le_one pos).mpr (enough k hk),div_mul_cancel₀ _ zero⟩
  have bounds (i : ι) (hi : i ∈ F) : 0 ≤ v i ∧ v i ≤ cap i := by
    obtain ⟨l,r,_⟩ := valid (owner i) (maps i hi)
    exact ⟨mul_nonneg l (hc i hi),(mul_le_mul_of_nonneg_right r (hc i hi)).trans_eq (one_mul _)⟩
  have groupMass (k : κ) (hk : k ∈ G) : (∑ i ∈ members k, v i) = need k := by
    calc
      _ = ∑ i ∈ members k, frac k*cap i := Finset.sum_congr rfl fun i hi =>
        congrArg (fun q => frac q*cap i) (Finset.mem_filter.mp hi).2
      _ = frac k*supply k := (Finset.mul_sum _ _ _).symm
      _ = need k := (valid k hk).2.2
  have total : (∑ i ∈ F, v i) = 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to maps v,← one]
    exact Finset.sum_congr rfl groupMass
  refine (unit_le_offer F cap price v bounds hp total.ge).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun i => price i*v i)]
  apply Finset.sum_le_sum
  intro k hk
  split_ifs with h
  · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (bounds i (Finset.mem_filter.mp hi).1).2
        (hp i (Finset.mem_filter.mp hi).1)
  · rw [← groupMass k hk,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have mem := (Finset.mem_filter.mp hi).1
    have eq := (Finset.mem_filter.mp hi).2
    exact mul_le_mul_of_nonneg_right (by simpa only [eq] using priced i mem (fun e => h (eq.symm.trans e)))
      (bounds i mem).1

#print axioms far_estimator
#print axioms near_estimator
#print axioms nearest_unit
end KMeansNearestGrid
