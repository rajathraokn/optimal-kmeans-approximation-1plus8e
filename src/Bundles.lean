import Stars
import RepresentativeBundles

/-! GP.5–GP.7 for labeled slices of a common metric. Representatives and
facility labels may have different types. The nearest-other test handles
the sole-representative case directly. -/
namespace KMeansConcreteBundles
open KMeansGridBundles KMeansStarPlan
open scoped BigOperators
variable {κ ι : Type*} [LinearOrder κ] [LinearOrder ι]

def other (S : Finset κ) (d : κ → κ → ℚ) (s : κ) :=
  if h : (S.erase s).Nonempty then ((S.erase s).image (d s)).min' (h.image (d s)) else 0

def bundle (S : Finset κ) (d : κ → κ → ℚ) (assign : κ → Finset ι) (dist : κ → ι → ℚ) (δ : ℚ) (s : κ) :=
  if (S.erase s).Nonempty then (assign s).filter (fun i => dist s i ≤ δ*other S d s) else assign s

theorem closest (S : Finset κ) (d : κ → κ → ℚ) (s : κ) (h : (S.erase s).Nonempty) :
    (∃ t ∈ S,t≠s ∧ d s t=other S d s) ∧ (∀ t ∈ S,t≠s → other S d s≤d s t) := by
  rw [other,dif_pos h]
  obtain ⟨t,mt,eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image (d s)))
  exact ⟨⟨t,(Finset.mem_erase.mp mt).2,(Finset.mem_erase.mp mt).1,eq⟩,fun t ht diff =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨t,Finset.mem_erase.mpr ⟨diff,ht⟩,rfl⟩)⟩

omit [LinearOrder ι] in
theorem distinct_bundles (S : Finset κ) (d : κ → κ → ℚ) (assign : κ → Finset ι) (dist : κ → ι → ℚ)
    (δ : ℚ) (hδ : 0≤δ) (small : 2*δ<1) (sym : ∀ s t,d s t=d t s)
    (sep : ∀ s ∈ S,∀ t ∈ S,t≠s → 0<d s t) (tri : ∀ s t i,d s t≤dist s i+dist t i)
    (s : κ) (hs : s ∈ S) (t : κ) (ht : t ∈ S) (diff : t≠s) :
    Disjoint (bundle S d assign dist δ s) (bundle S d assign dist δ t) := by
  have as_ : (S.erase s).Nonempty := ⟨t,Finset.mem_erase.mpr ⟨diff,ht⟩⟩
  have at_ : (S.erase t).Nonempty := ⟨s,Finset.mem_erase.mpr ⟨Ne.symm diff,hs⟩⟩
  have ls := (closest S d s as_).2 t ht diff
  have lt := (closest S d t at_).2 s hs (Ne.symm diff)
  rw [← sym s t] at lt
  simp only [bundle,if_pos as_,if_pos at_]
  apply Finset.disjoint_left.mpr
  intro i h1 h2
  have m1 := (Finset.mem_filter.mp h1).2
  have m2 := (Finset.mem_filter.mp h2).2
  nlinarith only [m1,m2,tri s t i,mul_le_mul_of_nonneg_left ls hδ,
    mul_le_mul_of_nonneg_left lt hδ,mul_lt_mul_of_pos_right small (sep s hs t ht diff)]

def owner (S : Finset κ) (P : κ → Finset ι) (i : ι) : Option κ :=
  (S.sort (· ≤ ·)).find? (fun s => decide (i ∈ P s))

theorem ownership (F : Finset ι) (S : Finset κ) (P : κ → Finset ι)
    (sub : ∀ s ∈ S,P s ⊆ F) (apart : ∀ s ∈ S,∀ t ∈ S,t≠s → Disjoint (P s) (P t)) :
    (∀ i,owner S P i ∈ S.insertNone) ∧ (∀ s ∈ S,pieces F (owner S P) (some s)=P s) := by
  have facts (i : ι) (s : κ) (eq : owner S P i=some s) : s ∈ S ∧ i ∈ P s :=
    ⟨(Finset.mem_sort _).mp (List.mem_of_find?_eq_some eq),by simpa using List.find?_some eq⟩
  constructor
  · intro i
    cases e : owner S P i with
    | none => exact Finset.none_mem_insertNone
    | some s => exact Finset.some_mem_insertNone.mpr (facts i s e).1
  · intro s hs
    ext i
    constructor
    · intro hi
      exact (facts i s (Finset.mem_filter.mp hi).2).2
    · intro hi
      refine Finset.mem_filter.mpr ⟨sub s hs hi,?_⟩
      cases h : owner S P i with
      | none =>
        have no := List.find?_eq_none.mp h s ((Finset.mem_sort _).mpr hs)
        simp [hi] at no
      | some t =>
        obtain ⟨ht,it⟩ := facts i t h
        have eq : t=s := by
          by_contra diff
          exact Finset.disjoint_left.mp (apart s hs t ht diff) hi it
        exact congrArg some eq

omit [LinearOrder κ] in
theorem separation (l : List κ) (V : κ → ℚ) (d : κ → κ → ℚ) (M : ℚ)
    (sym : ∀ i j,d i j=d j i)
    (pairs : l.Pairwise (fun i j => V i≤V j ∧ 4*M^2*V j<(d i j)^2))
    (s : κ) (hs : s ∈ l) (t : κ) (ht : t ∈ l) (diff : t≠s) :
    4*M^2*V s<(d s t)^2 ∧ 4*M^2*V t<(d s t)^2 := by
  induction l with
  | nil => simp at hs
  | cons i l ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp hs with eq|sm <;> rcases List.mem_cons.mp ht with eq'|tm
    · exact False.elim (diff (eq'.trans eq.symm))
    · subst s
      obtain ⟨le,sep⟩ := first t tm
      exact ⟨(mul_le_mul_of_nonneg_left le (by positivity)).trans_lt sep,sep⟩
    · subst t
      rw [sym s i]
      obtain ⟨le,sep⟩ := first s sm
      exact ⟨sep,(mul_le_mul_of_nonneg_left le (by positivity)).trans_lt sep⟩
    · exact ih tail sm tm

theorem deficit_bound (S : Finset κ) (d : κ → κ → ℚ) (assign : κ → Finset ι) (dist : κ → ι → ℚ)
    (δ M : ℚ) (y : ι → ℚ) (V : κ → ℚ) (s : κ)
    (hy : ∀ i ∈ assign s,0≤y i) (unit : ∑ i ∈ assign s,y i=1)
    (cost : (∑ i ∈ assign s,y i*(dist s i)^2)≤V s)
    (sep : ∀ t ∈ S,t≠s → M^2*V s<(d s t)^2) (pos : ∀ t ∈ S,t≠s → 0<d s t)
    (hδ : 0<δ) (hM : 0<M) :
    let P := bundle S d assign dist δ s
    0≤1-∑ i ∈ P,y i ∧ 1-∑ i ∈ P,y i ≤ 1/(δ*M)^2 := by
  by_cases h : (S.erase s).Nonempty
  · have ⟨t,ht,ne,eq⟩ := (closest S d s h).1
    have positive : 0<other S d s := eq ▸ pos t ht ne
    have spacing : M^2*V s<(other S d s)^2 := eq ▸ sep t ht ne
    let P := (assign s).filter (fun i => dist s i ≤ δ*other S d s)
    let c := 1-∑ i ∈ P,y i
    have nn : 0≤c := sub_nonneg.mpr (unit ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => hy i hi))
    have payment := missing_mass (assign s) y (dist s) (δ*other S d s) hy unit (mul_nonneg hδ.le positive.le)
    change c*(δ*other S d s)^2≤_ at payment
    have upper := (mul_le_mul_of_nonneg_left (payment.trans cost) (sq_nonneg M)).trans_lt spacing
    simp only [bundle,if_pos h]
    refine ⟨nn,(le_div_iff₀ (by positivity)).mpr ?_⟩
    change c*(δ*M)^2≤1
    by_contra! greater
    nlinarith only [upper,mul_lt_mul_of_pos_right greater (sq_pos_of_pos positive)]
  · simp [bundle,h,unit,sq_nonneg]

#print axioms ownership
#print axioms deficit_bound
end KMeansConcreteBundles
