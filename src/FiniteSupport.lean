import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import SparseRestriction

/-! Rational finite laws and the branchwise support reduction. A compression
selects actual states on its input list. Product extensions below operate
only on the current short lists. -/
namespace KMeansSupport
open scoped BigOperators Classical
noncomputable section

abbrev Law (X : Type*) := List (ℚ × X)
def mean (L : Law X) (f : X → ℚ) := (L.map (fun p => p.1*f p.2)).sum

def IsLaw (L : Law X) := (∀ p ∈ L, 0 ≤ p.1) ∧ (L.map Prod.fst).sum=1

theorem mean_mono (L : Law X) (pos : IsLaw L) {f g : X → ℚ} (h : ∀ s, f s ≤ g s) :
    mean L f ≤ mean L g := List.sum_le_sum (fun _ hp => mul_le_mul_of_nonneg_left (h _) (pos.1 _ hp))

theorem mean_add (L : Law X) (f g : X → ℚ) :
    mean L (fun s => f s+g s)=mean L f+mean L g := by
  simp only [mean,mul_add,List.sum_map_add]

theorem mean_sum (L : Law X) (A : Finset I) (f : I → X → ℚ) :
    mean L (fun s => ∑ i ∈ A, f i s)=∑ i ∈ A, mean L (f i) := by
  induction A using Finset.induction_on with
  | empty => simp [mean]
  | insert i A hi ih => simp only [Finset.sum_insert hi,mean_add,ih]

theorem mean_scale (L : Law X) (c : ℚ) (f : X → ℚ) :
    mean L (fun x => c*f x)=c*mean L f := by
  unfold mean; rw [← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro p _; ring

theorem mean_one (L : Law X) (h : IsLaw L) : mean L (fun _ => 1)=1 := by
  simpa [mean] using h.2

private theorem list_index (L : List X) (f : X → ℚ) :
    ∑ i : Fin L.length, f (L.get i) = (L.map f).sum := by
  rw [← List.sum_ofFn, ← List.ofFn_get L] at *
  simp

/-- Rational Carathéodory reduction on the feature vectors of the current
states. The new list has at most one more entry than the feature dimension
and carries only states on the supplied list. -/
theorem compress (L : Law X) (valid : IsLaw L) (J : Type*) [Fintype J] (φ : X → J → ℚ) :
    ∃ M : Law X, M.length ≤ Fintype.card J+1 ∧ IsLaw M ∧
      (∀ s ∈ M, ∃ t ∈ L, t.2=s.2) ∧ ∀ j, mean M (fun x => φ x j)=mean L (fun x => φ x j) := by
  let z := fun i : Fin L.length => φ (L.get i).2
  let w := fun i : Fin L.length => (L.get i).1
  let x := ∑ i, w i • z i
  have hx : x ∈ convexHull ℚ (Set.range z) :=
    mem_convexHull_of_exists_fintype w z (fun i => valid.1 _ (List.get_mem ..))
      ((list_index L Prod.fst).trans valid.2) (fun i => ⟨i,rfl⟩) rfl
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion,exists_prop] at hx
  obtain ⟨T,origin,ind,hull⟩ := hx
  obtain ⟨b,nonneg,total,rep⟩ := Finset.mem_convexHull'.mp hull
  let sel (v : T) := (origin v.2).choose
  have image (v : T) : z (sel v)=v := (origin v.2).choose_spec
  let pack := fun v : T => (b v,(L.get (sel v)).2)
  let M := T.attach.toList.map pack
  have size := ind.card_le_finrank_succ
  have dim := Submodule.finrank_le (vectorSpan ℚ (Set.range ((↑) : T → (J → ℚ))))
  have tc : T.card ≤ Fintype.card J+1 := by
    simpa [Module.finrank_fintype_fun_eq_card] using size.trans (Nat.add_le_add_right dim 1)
  have present s (hs : s ∈ M) : ∃ v : T, pack v=s := by
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hs; exact ⟨v,eq⟩
  have mt : (M.map Prod.fst).sum=1 := by
    simp only [M,List.map_map,Finset.sum_map_toList,pack,Function.comp_def,Finset.sum_attach,total]
  have ok : IsLaw M := ⟨fun s hs => by
    obtain ⟨v,rfl⟩ := present s hs; exact nonneg _ v.2,mt⟩
  refine ⟨M,by simpa [M] using tc,ok,?_,?_⟩
  · intro s hs
    obtain ⟨v,rfl⟩ := present s hs
    exact ⟨_,List.get_mem _ _,rfl⟩
  · intro j
    have act (v : T) : φ (L.get (sel v)).2 j = v.val j :=
      congrFun (image v) j
    have right : x j=mean L (fun s => φ s j) := by
      simpa only [x,w,z,mean,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
        list_index L (fun p => p.1*φ p.2 j)
    calc
      mean M (fun s => φ s j) = ∑ v ∈ T, b v*v j := by
        simp only [mean,M,List.map_map,Finset.sum_map_toList,Function.comp_def,pack,act,Finset.sum_attach]
        exact Finset.sum_attach T (fun v => b v*v j)
      _ = x j := by simpa using congrFun rep j
      _ = _ := right

def product (L : Law X) (R : Law Y) (combine : X → Y → Z) : Law Z :=
  L.flatMap (fun a => R.map (fun b => (a.1*b.1,combine a.2 b.2)))

theorem product_count (L : Law X) (R : Law Y) (combine : X → Y → Z) :
    (product L R combine).length=L.length*R.length := by
  simp [product,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]

theorem product_mean (L : Law X) (R : Law Y) (c : X → Y → Z) (f : Z → ℚ)
    (g : X → ℚ) (h : Y → ℚ) (split : ∀ a ∈ L, ∀ b ∈ R, f (c a.2 b.2)=g a.2*h b.2) :
    mean (product L R c) f=mean L g*mean R h := by
  induction L with
  | nil => simp [product,mean]
  | cons a xs ih =>
    have inner : ((R.map (fun b => (a.1*b.1,c a.2 b.2))).map (fun p => p.1*f p.2)).sum =
        (a.1*g a.2)*mean R h := by
      rw [List.map_map]; unfold mean; rw [← List.sum_map_mul_left]
      congr 1; apply List.map_congr_left; intro b hb
      simp only [Function.comp_def,split a (List.mem_cons_self ..) b hb]; ring
    simp only [product,List.flatMap_cons,mean,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [inner]
    have tail := ih (fun s hs => split s (List.mem_cons_of_mem _ hs))
    dsimp only [mean,product] at tail ⊢
    rw [tail]; ring

theorem product_valid (L : Law X) (R : Law Y) (c : X → Y → Z) (l : IsLaw L) (r : IsLaw R) :
    IsLaw (product L R c) := by
  constructor
  · intro p hp
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact mul_nonneg (l.1 _ ha) (r.1 _ hb)
  · have eq := product_mean L R c (fun _ => 1) (fun _ => 1) (fun _ => 1) (by simp)
    simpa [mean,l.2,r.2] using eq

def hit (H S : Finset X) : ℚ := if H ⊆ S then 1 else 0

def tests (F : Finset X) (d : ℕ) :=
  ((KMeansBudget.guesses F.toList d).map List.toFinset).toFinset

theorem test_count (F : Finset X) (d : ℕ) : (tests F d).card ≤ (1+F.card)^d := by
  have bound := KMeansBudget.guesses_count F.toList d
  exact (List.toFinset_card_le _).trans (by simpa using bound)

theorem is_test {H F : Finset X} (sub : H ⊆ F) {d : ℕ} (card : H.card ≤ d) : H ∈ tests F d := by
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  exact ⟨H.toList,(KMeansBudget.mem_guesses _ _ _).mpr ⟨by simpa using card,
    fun _ h => Finset.mem_toList.mpr (sub (Finset.mem_toList.mp h))⟩,by simp⟩

private theorem hit_union {A B S T H : Finset X} (dis : Disjoint A B) (sA : S ⊆ A) (tB : T ⊆ B)
    (cover : H ⊆ A ∪ B) : hit H (S ∪ T)=hit (H ∩ A) S*hit (H ∩ B) T := by
  have split : H ⊆ S ∪ T ↔ H ∩ A ⊆ S ∧ H ∩ B ⊆ T := by
    constructor
    · intro h
      constructor
      · intro x hx
        obtain ⟨hH,ha⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_union.mp (h hH)).resolve_right (fun ht => Finset.disjoint_left.mp dis ha (tB ht))
      · intro x hx
        obtain ⟨hH,hb⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_union.mp (h hH)).resolve_left (fun hs => Finset.disjoint_left.mp dis (sA hs) hb)
    · rintro ⟨l,r⟩ x hx
      rcases Finset.mem_union.mp (cover hx) with ha | hb
      · exact Finset.mem_union_left _ (l (Finset.mem_inter.mpr ⟨hx,ha⟩))
      · exact Finset.mem_union_right _ (r (Finset.mem_inter.mpr ⟨hx,hb⟩))
  by_cases a : H ∩ A ⊆ S <;> by_cases b : H ∩ B ⊆ T <;> simp [hit,split,a,b]

/-- An independent block extension followed by rational compression.
For d=2 this preserves cross-target edge moments. For d=4 it preserves
all moments required within a balanced or unbalanced action branch. -/
theorem extend_block (A B : Finset X) (dis : Disjoint A B) (d : ℕ)
    (L R : Law (Finset X)) (l : IsLaw L) (r : IsLaw R)
    (sA : ∀ p ∈ L, p.2 ⊆ A) (sB : ∀ p ∈ R, p.2 ⊆ B) :
    ∃ M : Law (Finset X), M.length ≤ (1+(A ∪ B).card)^d+1 ∧ IsLaw M ∧
      (∀ p ∈ M, ∃ a ∈ L, ∃ b ∈ R, p.2=a.2 ∪ b.2) ∧
      ∀ H ⊆ A ∪ B, H.card ≤ d →
        mean M (hit H)=mean L (hit (H ∩ A))*mean R (hit (H ∩ B)) := by
  let U := A ∪ B
  let raw := product L R (· ∪ ·)
  let keys := tests U d
  obtain ⟨M,size,vm,states,moments⟩ := compress raw (product_valid L R _ l r) (↑keys)
    (fun s j => hit j.val s)
  refine ⟨M,size.trans (by simpa [keys,U] using Nat.add_le_add_right (test_count U d) 1),vm,?_,?_⟩
  · intro p hp
    obtain ⟨v,hv,eq⟩ := states p hp
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact ⟨a,ha,b,hb,eq.symm⟩
  · intro H sub small
    exact (moments ⟨H,is_test sub small⟩).trans
      (product_mean L R _ _ _ _ (fun a ha b hb => hit_union dis (sA a ha) (sB b hb) sub))

abbrev Block (X : Type*) := Finset X × Law (Finset X)

def domain : List (Block X) → Finset X
  | [] => ∅
  | b::bs => b.1 ∪ domain bs

def reachable : List (Block X) → Finset X → Prop
  | [], s => s=∅
  | b::bs, s => ∃ a ∈ b.2, ∃ t, reachable bs t ∧ s=a.2 ∪ t

def ideal (bs : List (Block X)) (H : Finset X) : ℚ :=
  (bs.map (fun b => mean b.2 (hit (H ∩ b.1)))).prod

private theorem covers {bs : List (Block X)} {b : Block X} (mem : b ∈ bs) : b.1 ⊆ domain bs := by
  induction bs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with eq | hh
    · exact eq ▸ Finset.subset_union_left
    · exact Finset.Subset.trans (ih hh) Finset.subset_union_right

private theorem possible_subset (bs : List (Block X)) (support : ∀ b ∈ bs, ∀ p ∈ b.2, p.2 ⊆ b.1)
    (s : Finset X) (pos : reachable bs s) : s ⊆ domain bs := by
  induction bs generalizing s with
  | nil => rw [show s=∅ from pos]; exact Finset.empty_subset _
  | cons b bs ih =>
    obtain ⟨p,hp,t,hh,rfl⟩ := pos
    exact Finset.union_subset_union (support _ (List.mem_cons_self ..) _ hp)
      (ih (fun c hc => support c (List.mem_cons_of_mem _ hc)) _ hh)

private theorem domain_disjoint {b : Block X} (bs : List (Block X)) (dis : ∀ a ∈ bs, Disjoint b.1 a.1) :
    Disjoint b.1 (domain bs) := by
  induction bs with
  | nil => simp [domain]
  | cons a bs ih =>
    exact Finset.disjoint_union_right.mpr ⟨dis a (List.mem_cons_self ..),
      ih (fun c hc => dis c (List.mem_cons_of_mem _ hc))⟩

private theorem ideal_restrict (bs : List (Block X)) (H : Finset X) :
    ideal bs (H ∩ domain bs)=ideal bs H := by
  unfold ideal
  congr 1; apply List.map_congr_left; intro b hb
  rw [Finset.inter_assoc,Finset.inter_eq_right.mpr (covers hb)]

/-- Repeated compression of independent input blocks. Every returned set
is reachable by one state from every block; every joint inclusion through
degree d has its original product-law probability. The feature bound
depends on the total number of coordinates, not on the number of histories. -/
theorem compress_blocks (bs : List (Block X)) (d : ℕ)
    (disjoint : bs.Pairwise (fun a b => Disjoint a.1 b.1))
    (valid : ∀ b ∈ bs, IsLaw b.2 ∧ ∀ p ∈ b.2, p.2 ⊆ b.1) :
    ∃ M : Law (Finset X), M.length ≤ (1+(domain bs).card)^d+1 ∧ IsLaw M ∧
      (∀ s ∈ M, reachable bs s.2) ∧
      ∀ H ⊆ domain bs, H.card ≤ d → mean M (hit H)=ideal bs H := by
  induction bs with
  | nil =>
    refine ⟨[(1,∅)],by simp [domain],by simp [IsLaw],?_,?_⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst s; rfl
    · intro H sub _; have eq : H=∅ := Finset.subset_empty.mp sub
      simp [eq,ideal,mean,hit]
  | cons b bs ih =>
    have dis := List.pairwise_cons.mp disjoint
    have vr := valid b (List.mem_cons_self ..)
    have vs a (ha : a ∈ bs) := valid a (List.mem_cons_of_mem _ ha)
    obtain ⟨R,size,r,states,old⟩ := ih dis.2 vs
    have sB p (hp : p ∈ R) := possible_subset bs (fun a ha => (vs a ha).2) p.2 (states p hp)
    obtain ⟨M,sz,vm,cols,moms⟩ := extend_block b.1 (domain bs) (domain_disjoint bs dis.1)
      d b.2 R vr.1 r vr.2 sB
    refine ⟨M,sz,vm,?_,?_⟩
    · intro s hs
      obtain ⟨a,ha,t,ht,eq⟩ := cols s hs
      exact ⟨a,ha,t.2,states _ ht,eq⟩
    · intro H sub small
      rw [moms H sub small,old _ Finset.inter_subset_right ((Finset.card_le_card Finset.inter_subset_left).trans small),
        ideal_restrict]
      rfl

#print axioms compress_blocks

#print axioms compress
#print axioms extend_block
end
end KMeansSupport
