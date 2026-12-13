import Pieces

/-! Complete nearest-unit splitting: select the least-cost unit for every
client, cut each original facility at those coordinates, and return sets of
positive-mass labeled pieces for all the units. -/
namespace KMeansNearestPieces
open KMeansNearestGrid KMeansPieces
open scoped BigOperators
variable {ι J : Type*} [LinearOrder ι]
def alloc (F : Finset ι) (cap price : ι → ℚ) := cheapest cap price (F.sort (· ≤ ·)) 1
def value (F : Finset ι) (cap price : ι → ℚ) (i : ι) := ((alloc F cap price).lookup i).getD 0

private theorem read_member (l : List (ι × ℚ)) (nd : (l.map Prod.fst).Nodup) (p : ι × ℚ) (hp : p ∈ l) :
    l.lookup p.1=some p.2 := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    obtain ⟨i,w⟩ := a
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hp with rfl|mem
    · simp
    · have diff : p.1≠i := fun e => fresh (e ▸ List.mem_map.mpr ⟨p,mem,rfl⟩)
      simp only [List.lookup_cons,show (p.1 == i)=false from beq_eq_false_iff_ne.mpr diff,ih tail mem]

theorem allocation (F : Finset ι) (cap price : ι → ℚ) (hc : ∀ i ∈ F,0≤cap i)
    (full : 1≤∑ i ∈ F,cap i) (hp : ∀ i ∈ F,0≤price i) :
    let v := value F cap price
    (∀ i ∈ F,0≤v i ∧ v i≤cap i) ∧ (∑ i ∈ F,v i)=1 ∧
    (∑ i ∈ F,price i*v i)=unitCost F cap price ∧
    ∀ i ∈ F,∀ j ∈ F,0<v i → v j<cap j → price i ≤ price j := by
  let l := F.sort (· ≤ ·)
  let a := alloc F cap price
  let v := value F cap price
  have sortSum (f : ι → ℚ) : (l.map f).sum=∑ i ∈ F, f i :=
    ((F.sort_perm_toList _).map f).sum_eq.trans (Finset.sum_map_toList _ _)
  have facility (i : ι) : i ∈ l ↔ i ∈ F := Finset.mem_sort _
  obtain ⟨labels,bounds,mass,_⟩ := nearest_unit cap price l (fun i h => hc i ((facility i).mp h))
    ((sortSum cap).symm ▸ full) (fun i h => hp i ((facility i).mp h))
  have distinct : (a.map Prod.fst).Nodup := labels.nodup_iff.mpr (F.sort_nodup _)
  have read (p : ι × ℚ) (mem : p ∈ a) : v p.1=p.2 := by
    change (a.lookup p.1).getD 0=p.2
    rw [read_member a distinct p mem]; rfl
  have row (i : ι) (hi : i ∈ F) : (i,v i) ∈ a := by
    obtain ⟨⟨j,w⟩,mem,e⟩ := List.mem_map.mp (labels.mem_iff.mpr ((facility i).mpr hi))
    change j=i at e
    subst j
    rw [show v i=w from read _ mem]
    exact mem
  have reorder (f : ι → ℚ) : (∑ i ∈ F,f i)=(a.map (fun p => f p.1)).sum := by
    rw [← sortSum]; exact ((labels.map f).sum_eq).symm.trans (by simp [List.map_map]; rfl)
  let pred := fun i j => decide (price i≤price j)
  let ord := l.mergeSort pred
  have perm : ord.Perm l := List.mergeSort_perm _ _
  have ordered : ord.Pairwise (fun i j => price i≤price j) := by
    have tr (a b c : ι) (ab : pred a b=true) (bc : pred b c=true) : pred a c=true := by
      simp only [pred,decide_eq_true_eq] at ab bc ⊢
      exact ab.trans bc
    have tot (a b : ι) : (pred a b || pred b a)=true := by simpa [pred] using le_total (price a) (price b)
    simpa [ord,pred] using List.pairwise_mergeSort (le:=pred) tr tot l
  have sorted := fill_order cap price ord 1 ordered (by norm_num)
    (fun i h => hc i ((facility i).mp (perm.mem_iff.mp h)))
  refine ⟨fun i hi => bounds (i,v i) (row i hi),?_,?_,fun i hi j hj => sorted (i,v i) (row i hi) (j,v j) (row j hj)⟩
  · rw [reorder v,show (a.map (fun p => v p.1))=a.map Prod.snd from List.map_congr_left read]
    exact mass
  · rw [reorder]
    change (a.map (fun p => price p.1*v p.1)).sum=(a.map (fun p => price p.1*p.2)).sum
    congr 1
    exact List.map_congr_left fun p mem => congrArg (fun z => price p.1*z) (read p mem)

abbrev Label (ι : Type*) := ι × (ℚ × ℚ)

def table (F : Finset ι) (C : Finset J) (cap : ι → ℚ) (v : J → ι → ℚ) : Finset (Label ι) :=
  F.biUnion (fun i => (slices C (cap i) (fun j => v j i)).toFinset.image (Prod.mk i))

def unitPieces (F : Finset ι) (C : Finset J) (cap : ι → ℚ) (v : J → ι → ℚ) (j : J) :=
  (table F C cap v).filter (fun p => p.2.2≤v j p.1)

theorem table_mem (F : Finset ι) (C : Finset J) (cap : ι → ℚ) (v : J → ι → ℚ) (p : Label ι) :
    p ∈ table F C cap v ↔ p.1 ∈ F ∧ p.2 ∈ slices C (cap p.1) (fun j => v j p.1) := by
  rcases p with ⟨i,z⟩
  simp [table]

private theorem table_sum (F : Finset ι) (C : Finset J) (cap : ι → ℚ) (v : J → ι → ℚ) (f : Label ι → ℚ) :
    (∑ p ∈ table F C cap v,f p)=∑ i ∈ F,((slices C (cap i) (fun j => v j i)).map (fun p => f (i,p))).sum := by
  rw [table,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image]
    · apply List.sum_toFinset
      have ends := upperEnds 0 ((cuts C (cap i) (fun j => v j i)).sort (· ≤ ·))
      have distinct : (List.map Prod.snd (slices C (cap i) (fun j => v j i))).Nodup :=
        ends.symm ▸ Finset.sort_nodup _ _
      exact distinct.of_map Prod.snd
    · intro a _ b _ eq
      exact (Prod.mk.inj eq).2
  · intro i _ j _ diff
    apply Finset.disjoint_left.mpr
    intro z h k
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨b,_,e⟩ := Finset.mem_image.mp k
    exact diff (Prod.mk.inj e).1.symm

theorem unit_price (F : Finset ι) (C : Finset J) (cap : ι → ℚ) (v : J → ι → ℚ) (cost : ι → ℚ)
    (hc : ∀ i ∈ F,0≤cap i) (bounds : ∀ j ∈ C,∀ i ∈ F,0≤v j i ∧ v j i≤cap i) (j : J) (hj : j ∈ C) :
    (∑ p ∈ unitPieces F C cap v j,cost p.1*heft p.2)=∑ i ∈ F,cost i*v j i := by
  rw [unitPieces,Finset.sum_filter,table_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let l := slices C (cap i) (fun j => v j i)
  have unit := (slices_spec C (cap i) (fun j => v j i) (hc i hi) (fun j hh => bounds j hh i hi)).2.2.2 j hj
  have factor (r : List (ℚ × ℚ)) :
      (r.map (fun z => if z.2≤v j i then cost i*heft z else 0)).sum=cost i*prefixMass (v j i) r := by
    induction r with
    | nil => simp [prefixMass]
    | cons h t ih =>
      change (if h.2≤v j i then cost i*heft h else 0)+(t.map (fun z => if z.2≤v j i then cost i*heft z else 0)).sum = cost i*((if h.2≤v j i then heft h else 0)+prefixMass (v j i) t)
      rw [ih,mul_add]
      split <;> simp
  exact (factor l).trans (congrArg (fun x => cost i*x) unit)

/-- The GP.1 physical data, computed directly from the LP opening vector. -/
theorem nearest_piece_units (F : Finset ι) (C : Finset J) (cap : ι → ℚ) (price : J → ι → ℚ)
    (hc : ∀ i ∈ F,0≤cap i) (full : 1≤∑ i ∈ F,cap i) (hp : ∀ j ∈ C,∀ i ∈ F,0≤price j i) :
    let v := fun j => value F cap (price j)
    (∀ p ∈ table F C cap v,0<heft p.2) ∧
    ∀ j ∈ C, (∑ p ∈ unitPieces F C cap v j,heft p.2)=1 ∧
      (∑ p ∈ unitPieces F C cap v j,price j p.1*heft p.2)=unitCost F cap (price j) ∧
      ∀ a ∈ unitPieces F C cap v j, ∀ b ∈ table F C cap v,b ∉ unitPieces F C cap v j → price j a.1≤price j b.1 := by
  let v := fun j => value F cap (price j)
  have h (j : J) (hj : j ∈ C) := allocation F cap (price j) hc full (hp j hj)
  have bounds := fun j hj => (h j hj).1
  have shape (p : Label ι) (hp : p ∈ table F C cap v) :
      0≤p.2.1 ∧ 0<heft p.2 ∧ p.2.2≤cap p.1 := by
    obtain ⟨fi,mem⟩ := (table_mem F C cap v p).mp hp
    exact (slices_spec C _ (fun j => v j p.1) (hc _ fi) (fun j hj => bounds j hj _ fi)).2.1 _ mem
  refine ⟨fun p hm => (shape p hm).2.1,?_⟩
  intro j hj
  refine ⟨?_,(unit_price F C cap v (price j) hc bounds j hj).trans (h j hj).2.2.1,?_⟩
  · have one := unit_price F C cap v (fun _ => 1) hc bounds j hj
    simpa only [one_mul] using one.trans (by simpa only [one_mul] using (h j hj).2.1)
  · intro a ha b hb out
    obtain ⟨present,take⟩ := Finset.mem_filter.mp ha
    have ⟨left,strict,_⟩ := shape a present
    have omitted : v j b.1<b.2.2 := by by_contra! fit; exact out (Finset.mem_filter.mpr ⟨hb,fit⟩)
    apply (h j hj).2.2.2 a.1 ((table_mem _ _ _ _ _).mp present).1 b.1 ((table_mem _ _ _ _ _).mp hb).1
    · change 0<a.2.2-a.2.1 at strict
      exact lt_of_lt_of_le (by linarith : 0<a.2.2) take
    · exact omitted.trans_le (shape b hb).2.2

theorem table_size (F : Finset ι) (C : Finset J) (cap : ι → ℚ) (v : J → ι → ℚ)
    (hc : ∀ i ∈ F,0≤cap i) (bounds : ∀ j ∈ C,∀ i ∈ F,0≤v j i ∧ v j i≤cap i) :
    (table F C cap v).card ≤ F.card*(C.card+1) ∧ (∑ p ∈ table F C cap v,heft p.2)=∑ i ∈ F, cap i := by
  constructor
  · have each (i : ι) (hi : i ∈ F) : ((slices C (cap i) (fun j => v j i)).toFinset.image (Prod.mk i)).card ≤ C.card+1 :=
      Finset.card_image_le.trans ((List.toFinset_card_le _).trans ((slices_spec C _ (fun j => v j i) (hc i hi)
        (fun j hj => bounds j hj i hi)).1))
    exact (Finset.card_biUnion_le.trans (Finset.sum_le_sum each)).trans_eq (by simp)
  · rw [table_sum]
    exact Finset.sum_congr rfl fun i hi => (slices_spec C _ (fun j => v j i) (hc i hi)
      (fun j hj => bounds j hj i hi)).2.2.1

#print axioms table_size
#print axioms nearest_piece_units
end KMeansNearestPieces
