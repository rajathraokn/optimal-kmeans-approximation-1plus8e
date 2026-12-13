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

def product (L : Law X) (R : Law Y) (combine : X → Y → Z) : Law Z :=
  L.flatMap (fun a => R.map (fun b => (a.1*b.1,combine a.2 b.2)))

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


end
end KMeansSupport
