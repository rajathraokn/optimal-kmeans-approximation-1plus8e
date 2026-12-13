import NearestUnits
import PreparedLeaves

/-! Copies in the denominator-Δ grid. A label (i,t) is the t-th physical
copy of facility i, with zero-based copy indices. Each client chooses its
own least-cost Δ copies, sharing the common global table of copies. -/
namespace KMeansPhysicalGrid

open KMeansNearestGrid
open scoped BigOperators

variable {ι : Type*}

def chooseCounts (copies : ι → ℕ) : List ι → ℕ → List (ι × ℕ)
  | [], _ => []
  | i :: l, d => (i,min d (copies i)) :: chooseCounts copies l (d-min d (copies i))

theorem fill_scales (copies : ι → ℕ) (g : ℚ) (hg : 0 ≤ g) (l : List ι) (d : ℕ) :
    fill (fun i => g*(copies i : ℚ)) l (g*(d : ℚ)) =
      (chooseCounts copies l d).map (fun p => (p.1,g*(p.2 : ℚ))) := by
  induction l generalizing d with
  | nil => rfl
  | cons i l ih =>
    have hmin : min (g*(d : ℚ)) (g*(copies i : ℚ)) = g*(min d (copies i) : ℕ) := by
      by_cases h : d ≤ copies i
      · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hg)]
      · have h' := (le_of_not_ge h)
        rw [min_eq_right h',min_eq_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h') hg)]
    simp only [fill,chooseCounts,List.map_cons,hmin]
    rw [← mul_sub,← Nat.cast_sub (min_le_left d (copies i)),ih]

theorem count_labels (copies : ι → ℕ) (l : List ι) (d : ℕ) :
    (chooseCounts copies l d).map Prod.fst = l := by
  induction l generalizing d with
  | nil => rfl
  | cons i l ih => simp [chooseCounts,ih]

theorem count_bounds (copies : ι → ℕ) (l : List ι) (d : ℕ) :
    ∀ p ∈ chooseCounts copies l d, p.2 ≤ copies p.1 := by
  induction l generalizing d with
  | nil => simp [chooseCounts]
  | cons i l ih =>
    intro p hp
    rcases List.mem_cons.mp hp with he|hr
    · subst p
      exact min_le_right _ _
    · exact ih _ p hr

theorem count_total (copies : ι → ℕ) (l : List ι) (d : ℕ) :
    ((chooseCounts copies l d).map Prod.snd).sum = min d (l.map copies).sum := by
  induction l generalizing d with
  | nil => simp [chooseCounts]
  | cons i l ih =>
    simp only [chooseCounts,List.map_cons,List.sum_cons,ih]
    omega

variable [LinearOrder ι]

def pieces : List (ι × ℕ) → Finset (ι × ℕ)
  | [] => ∅
  | (i,m) :: tail => ((Finset.range m).image (Prod.mk i)) ∪ pieces tail

theorem mem_pieces (l : List (ι × ℕ)) (i : ι) (n : ℕ) :
    (i,n) ∈ pieces l ↔ ∃ k, (i,k) ∈ l ∧ n < k := by
  induction l with
  | nil => simp [pieces]
  | cons p l ih =>
    rcases p with ⟨j,m⟩
    simp only [pieces,Finset.mem_union,Finset.mem_image,Finset.mem_range,Prod.mk.injEq,ih,
      List.mem_cons]
    constructor
    · rintro (⟨a,ha,h,rfl⟩|⟨k,hk,hl⟩)
      · exact ⟨m,Or.inl ⟨h.symm,rfl⟩,ha⟩
      · exact ⟨k,Or.inr hk,hl⟩
    · rintro ⟨k,(⟨rfl,rfl⟩|hl),hn⟩
      · exact Or.inl ⟨n,hn,rfl,rfl⟩
      · exact Or.inr ⟨k,hl,hn⟩

theorem pieces_sum {M : Type*} [AddCommMonoid M] (l : List (ι × ℕ))
    (distinct : (l.map Prod.fst).Nodup) (f : ι → M) :
    (∑ p ∈ pieces l, f p.1) = (l.map fun p => p.2 • f p.1).sum := by
  induction l with
  | nil => simp [pieces]
  | cons p tail ih =>
    rcases p with ⟨i,m⟩
    obtain ⟨fresh,hd⟩ := List.nodup_cons.mp distinct
    have d : Disjoint ((Finset.range m).image (Prod.mk i)) (pieces tail) := by
      rw [Finset.disjoint_left]
      rintro _ h hp
      obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨k,hk,_⟩ := (mem_pieces tail i n).mp hp
      exact fresh (List.mem_map.mpr ⟨(i,k),hk,rfl⟩)
    simp only [pieces,Finset.sum_union d,List.map_cons,List.sum_cons,ih hd]
    congr 1
    rw [Finset.sum_image]
    · simp
    · intro a _ b _ hab
      exact (Prod.mk.inj hab).2

def ordered (F : Finset ι) (price : ι → ℚ) :=
  (F.sort (· ≤ ·)).mergeSort (fun i j => decide (price i ≤ price j))

def selected (F : Finset ι) (copies : ι → ℕ) (price : ι → ℚ) (d : ℕ) :=
  pieces (chooseCounts copies (ordered F price) d)

/-- Total number, physical availability, and exact rational bill of the
actual selected copy set. -/
theorem selected_spec (F : Finset ι) (copies : ι → ℕ) (price : ι → ℚ)
    (d : ℕ) (hd : 0 < d) (size : d ≤ ∑ i ∈ F, copies i) :
    let S := selected F copies price d
    S.card = d ∧ (∀ p ∈ S, p.1 ∈ F ∧ p.2 < copies p.1) ∧
    ((1 : ℚ)/d)*(∑ p ∈ S, price p.1) =
      unitCost F (fun i => ((1 : ℚ)/d)*(copies i : ℚ)) price := by
  let l := ordered F price
  let a := chooseCounts copies l d
  let g : ℚ := 1/d
  have perm : l.Perm (F.sort (· ≤ ·)) := List.mergeSort_perm _ _
  have dist : (a.map Prod.fst).Nodup := by
    rw [show a.map Prod.fst = l from count_labels copies l d]
    exact perm.nodup_iff.mpr (F.sort_nodup _)
  have size' : d ≤ (l.map copies).sum := by
    rwa [(perm.map copies).sum_eq,((F.sort_perm_toList _).map _).sum_eq,Finset.sum_map_toList]
  have gd : g*(d : ℚ) = 1 := by
    dsimp [g]
    field_simp
  have ng : 0 ≤ g := by dsimp [g]; positivity
  change (pieces a).card = d ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · have card := pieces_sum a dist (fun _ => (1 : ℕ))
    simpa [a,count_total,min_eq_left size'] using card
  · rintro ⟨i,n⟩ hp
    obtain ⟨m,hm,hn⟩ := (mem_pieces a i n).mp hp
    have hl : i ∈ l := (count_labels copies l d) ▸ List.mem_map.mpr ⟨(i,m),hm,rfl⟩
    exact ⟨(Finset.mem_sort _).mp (perm.mem_iff.mp hl),hn.trans_le (count_bounds copies l d _ hm)⟩
  · change g*(∑ p ∈ pieces a, price p.1) = bill price (fill (fun i => g*(copies i : ℚ)) l 1)
    rw [← gd,fill_scales copies g ng l d,pieces_sum a dist price]
    change g*(a.map _).sum = bill price (a.map _)
    have bill_eq (v : List (ι × ℕ)) :
        g*(v.map (fun p => p.2 • price p.1)).sum =
          bill price (v.map (fun p => (p.1,g*(p.2 : ℚ)))) := by
      induction v with
      | nil => simp [bill]
      | cons p xs ih =>
        simp only [List.map_cons,List.sum_cons,mul_add,bill,List.map_map,nsmul_eq_mul] at ih ⊢
        linarith only [ih,show g*((p.2 : ℚ)*price p.1) = price p.1*(g*(p.2 : ℚ)) by ring]
    exact bill_eq a

/-- The two GP.29 estimates share the same physical set of copies. Their
data are the nominal mass and backup bundle for a near client, or the
supplier ownership and retained demands for a far client. -/
inductive ClientCharge (ι κ : Type*) where
  | near (backup : Finset ι) (offer : ι → ℚ) (L ν : ℚ)
  | far (groups : Finset κ) (owner : ι → κ) (own : κ) (need ceiling : κ → ℚ)

variable {κ : Type*} [DecidableEq κ]

def ClientCharge.value (F : Finset ι) (cap price : ι → ℚ) : ClientCharge ι κ → ℚ
  | .near _ v L ν => (∑ i ∈ F, price i*v i) + L*((1-∑ i ∈ F, v i)^2/(4*ν)+ν)
  | .far G owner own need ceil => ∑ k ∈ G, if k=own then
      (∑ i ∈ F.filter (fun i => owner i=k), price i*cap i) else ceil k*need k

def ClientCharge.valid (F : Finset ι) (cap price : ι → ℚ) : ClientCharge ι κ → Prop
  | .near H v L ν => H ⊆ F ∧ (∀ i ∈ F, 0 ≤ v i ∧ v i ≤ cap i) ∧
      (∀ i ∈ H, price i ≤ L) ∧ 1 ≤ ∑ i ∈ H, cap i ∧ 0 ≤ L ∧ 0 < ν
  | .far G owner own need ceil => (∀ i ∈ F, owner i ∈ G) ∧
      (∀ k ∈ G, 0 ≤ need k) ∧ (∀ k ∈ G, need k ≤ ∑ i ∈ F.filter (fun i => owner i=k), cap i) ∧
      (∑ k ∈ G, need k = 1) ∧ ∀ i ∈ F, owner i ≠ own → price i ≤ ceil (owner i)

theorem charge_bounds (F : Finset ι) (cap price : ι → ℚ) (b : ClientCharge ι κ)
    (hc : ∀ i ∈ F, 0 ≤ cap i) (hp : ∀ i ∈ F, 0 ≤ price i) (valid : b.valid F cap price) :
    1 ≤ ∑ i ∈ F, cap i ∧ unitCost F cap price ≤ b.value F cap price := by
  cases b with
  | near H v L ν =>
    obtain ⟨sub,bounds,cheap,backup,pos,tol⟩ := valid
    exact ⟨backup.trans (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => hc i hi)),
      near_estimator F H cap price v L ν sub bounds hp cheap backup pos tol⟩
  | far G owner own need ceil =>
    obtain ⟨maps,nn,enough,one,priced⟩ := valid
    constructor
    · rw [← Finset.sum_fiberwise_of_maps_to maps cap,← one]
      exact Finset.sum_le_sum enough
    · exact far_estimator F G owner own cap price need ceil maps hc hp nn enough one priced

/-- Two disjoint half-units at distances at most D+K from the client
form the required near-client backup. The radii may be arbitrary
rational bounds, so this applies with K = (1+δ)L_s in GP.29. -/
theorem backup_pair (H K F : Finset ι) (cap d : ι → ℚ) (D r L : ℚ)
    (hH : H ⊆ F) (hK : K ⊆ F) (disj : Disjoint H K)
    (one : 1/2 ≤ ∑ i ∈ H,cap i) (two : 1/2 ≤ ∑ i ∈ K,cap i)
    (nn : ∀ i ∈ F, 0 ≤ d i) (nearH : ∀ i ∈ H, d i ≤ D+r)
    (nearK : ∀ i ∈ K, d i ≤ D+r) (budget : (D+r)^2 ≤ L) :
    H ∪ K ⊆ F ∧ (∀ i ∈ H ∪ K, (d i)^2 ≤ L) ∧ 1 ≤ ∑ i ∈ H ∪ K, cap i := by
  have sub := Finset.union_subset hH hK
  refine ⟨sub,?_,?_⟩
  · intro i hi
    have le := (Finset.mem_union.mp hi).elim (nearH i) (nearK i)
    exact (pow_le_pow_left₀ (nn i (sub hi)) le 2).trans budget
  · rw [Finset.sum_union disj]
    linarith

/-- In a prepared grid the clients may share copies. This theorem
constructs every selected physical set, derives total availability from
the per-client supplies, and charges their aggregate physical cost to the
actual numeric Stage B objective. -/
theorem physical_output {J : Type*} (C : Finset J) (F : Finset ι) (d : ℕ) (hd : 0 < d)
    (copies : ι → ℕ) (price : J → ι → ℚ) (b : J → ClientCharge ι κ)
    (hp : ∀ j ∈ C, ∀ i ∈ F, 0 ≤ price j i)
    (valid : ∀ j ∈ C, (b j).valid F (fun i => (1/(d : ℚ))*(copies i : ℚ)) (price j)) :
    let S := fun j => selected F copies (price j) d
    let cap := fun i => (1/(d : ℚ))*(copies i : ℚ)
    (∀ j ∈ C, (S j).card = d ∧ ∀ p ∈ S j, p.1 ∈ F ∧ p.2 < copies p.1) ∧
      (∑ j ∈ C, (1/(d : ℚ))*(∑ p ∈ S j, price j p.1)) ≤
        ∑ j ∈ C, (b j).value F cap (price j) := by
  let cap := fun i => (1/(d : ℚ))*(copies i : ℚ)
  have hc : ∀ i ∈ F, 0 ≤ cap i := by intro i _; dsimp [cap]; positivity
  have aux (j : J) (hj : j ∈ C) := charge_bounds F cap (price j) (b j) hc (hp j hj) (valid j hj)
  have count (j : J) (hj : j ∈ C) : d ≤ ∑ i ∈ F, copies i := by
    have h := (aux j hj).1
    dsimp [cap] at h
    rw [← Finset.mul_sum,one_div,mul_comm,← div_eq_mul_inv] at h
    have h' := (le_div_iff₀ (by exact_mod_cast hd : (0 : ℚ) < d)).mp h
    rw [one_mul] at h'
    exact_mod_cast h'
  constructor
  · intro j hj
    have h := selected_spec F copies (price j) d hd (count j hj)
    exact ⟨h.1,h.2.1⟩
  · apply Finset.sum_le_sum
    intro j hj
    exact (selected_spec F copies (price j) d hd (count j hj)).2.2.le.trans (aux j hj).2

/-- Interface to equation (32). Only the bound on the aggregate Stage B
estimator is used. Physical per-client input costs are computed by this
module. -/
theorem prepared_output_total {J : Type*} (C : Finset J) (F : Finset ι)
    (d : ℕ) (hd : 0 < d) (copies : ι → ℕ) (price : J → ι → ℚ)
    (b : J → ClientCharge ι κ) (fractional : J → ℝ) (L floor η : ℝ)
    (hp : ∀ j ∈ C, ∀ i ∈ F, 0 ≤ price j i)
    (valid : ∀ j ∈ C, (b j).valid F (fun i => (1/(d : ℚ))*(copies i : ℚ)) (price j))
    (nonneg : ∀ i ∈ C, 0 ≤ fractional i) (hη : 0 ≤ η) (hfloor : 0 ≤ floor)
    (lp : ∑ i ∈ C, fractional i ≤ L) (floorBudget : C.card*floor ≤ η*L)
    (stageB : ((∑ j ∈ C, (b j).value F (fun i => (1/(d : ℚ))*(copies i : ℚ)) (price j) : ℚ) : ℝ)
      ≤ (1+η)*∑ j ∈ C, max (fractional j) floor) :
    ∑ j ∈ C, (((1/(d : ℚ))*(∑ p ∈ selected F copies (price j) d, price j p.1) : ℚ) : ℝ) ≤
      (1+η)^2*L := by
  refine KMeansAccuracy.prepared_total C _ fractional L floor η nonneg hη hfloor lp floorBudget
    (le_trans ?_ stageB)
  exact_mod_cast (physical_output C F d hd copies price b hp valid).2

#print axioms selected_spec
#print axioms backup_pair
#print axioms physical_output
#print axioms prepared_output_total
end KMeansPhysicalGrid
