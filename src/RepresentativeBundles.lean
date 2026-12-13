import Mathlib.Tactic

/-! Representative selection and the bundle facts in GP.5--GP.7.
Selection uses rational squared comparisons, including equality at the
assignment radius, and a fixed tie ordering on the clients. -/
namespace KMeansGridBundles
open scoped BigOperators

variable {X : Type*}

def choose (near : X → X → Bool) : ℕ → List X → List X
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, i :: l => i :: choose near fuel (l.filter (fun j => !(near i j)))

theorem choose_spec (near : X → X → Bool) (reflex : ∀ i, near i i = true)
    (key : X → ℚ) (fuel : ℕ) (l : List X)
    (sorted : l.Pairwise (fun i j => key i ≤ key j)) (size : l.length ≤ fuel) :
    let S := choose near fuel l
    (∀ i ∈ S, i ∈ l) ∧ S.Pairwise (fun i j => key i ≤ key j ∧ near i j=false) ∧
    ∀ j ∈ l, ∃ i ∈ S, key i ≤ key j ∧ near i j=true := by
  induction fuel generalizing l with
  | zero =>
    have empty : l=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    simp [empty,choose]
  | succ n ih =>
    cases l with
    | nil => simp [choose]
    | cons i l =>
      have ⟨hl,tail⟩ := List.pairwise_cons.mp sorted
      let left := l.filter (fun j => !(near i j))
      have small := (List.length_filter_le (fun j => !(near i j)) l).trans (show l.length ≤ n by simpa using size)
      have ord : left.Pairwise (fun i j => key i ≤ key j) := tail.filter _
      obtain ⟨sub,sep,cover⟩ := ih left ord small
      simp only [choose,List.mem_cons,List.pairwise_cons]
      refine ⟨?_,⟨?_,sep⟩,?_⟩
      · intro j hj
        rcases hj with rfl|hj
        · exact Or.inl rfl
        · exact Or.inr (List.mem_filter.mp (sub j hj)).1
      · intro j hj
        obtain ⟨mem,far⟩ := List.mem_filter.mp (sub j hj)
        exact ⟨hl j mem,by simpa using far⟩
      · intro j hj
        rcases hj with rfl|mem
        · exact ⟨_,Or.inl rfl,le_rfl,reflex _⟩
        · by_cases h : near i j=true
          · exact ⟨i,Or.inl rfl,hl j mem,h⟩
          · have inside : j ∈ left := List.mem_filter.mpr ⟨mem,by simpa using h⟩
            obtain ⟨s,hs,sign,close⟩ := cover j inside
            exact ⟨s,Or.inr hs,sign,close⟩

def representatives (C : List X) (V : X → ℚ) (d : X → X → ℚ) (M : ℚ) : List X :=
  let sorted := C.mergeSort (fun i j => decide (V i ≤ V j))
  choose (fun i j => decide ((d i j)^2 ≤ 4*M^2*V j)) C.length sorted

theorem representatives_spec (C : List X) (V : X → ℚ) (d : X → X → ℚ) (M : ℚ)
    (diag : ∀ x, d x x = 0) (hn : ∀ x, 0 ≤ V x) :
    let S := representatives C V d M
    (∀ s ∈ S, s ∈ C) ∧ S.Pairwise (fun s t => V s ≤ V t ∧ 4*M^2*V t < (d s t)^2) ∧
      ∀ j ∈ C, ∃ s ∈ S, V s ≤ V j ∧ (d s j)^2 ≤ 4*M^2*V j := by
  let pred := fun i j => decide (V i ≤ V j)
  let L := C.mergeSort pred
  let near := fun i j => decide ((d i j)^2 ≤ 4*M^2*V j)
  have tr (a b c : X) (ab : pred a b=true) (bc : pred b c=true) : pred a c=true := by
    simp only [pred,decide_eq_true_eq] at ab bc ⊢
    exact ab.trans bc
  have tot (a b : X) : (pred a b || pred b a)=true := by
    simpa [pred] using le_total (V a) (V b)
  have sorted : L.Pairwise (fun i j => V i ≤ V j) := by
    simpa only [L,pred,decide_eq_true_eq] using List.pairwise_mergeSort (le := pred) tr tot C
  have perm : L.Perm C := List.mergeSort_perm _ _
  have refl (i : X) : near i i=true := by
    simp only [near,diag,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,decide_eq_true_eq]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hn i)
  obtain ⟨sub,pairs,cover⟩ := choose_spec near refl V C.length L sorted perm.length_eq.le
  refine ⟨fun s hs => perm.mem_iff.mp (sub s hs),?_,?_⟩
  · exact pairs.imp fun e => ⟨e.1,by simpa [near] using e.2⟩
  · intro j hj
    obtain ⟨s,sm,vs,ds⟩ := cover j (perm.mem_iff.mpr hj)
    exact ⟨s,sm,vs,by simpa [near] using ds⟩

variable [LinearOrder X]

/-- Can be evaluated with ℚ distances. Tie choices only affect ownership. -/
def representativeFor (S : List X) (V : X → ℚ) (d : X → X → ℚ) (M : ℚ) (j : X) :=
  S.find? (fun s => decide (V s ≤ V j ∧ (d s j)^2 ≤ 4*M^2*V j))

omit [LinearOrder X] in
theorem representative_for (C : List X) (V : X → ℚ) (d : X → X → ℚ) (M : ℚ) (j : X)
    (hj : j ∈ C) (diag : ∀ x, d x x=0) (hn : ∀ x, 0 ≤ V x) :
    let S := representatives C V d M
    ∃ s ∈ S, representativeFor S V d M j=some s ∧ V s ≤ V j ∧ (d s j)^2 ≤ 4*M^2*V j := by
  let S := representatives C V d M
  obtain ⟨_,_,cov⟩ := representatives_spec C V d M diag hn
  obtain ⟨w,hm,prop⟩ := cov j hj
  cases h : representativeFor S V d M j with
  | none =>
    have hn' := List.find?_eq_none.mp h w hm
    simp [prop] at hn'
  | some s =>
    refine ⟨s,List.mem_of_find?_eq_some h,h,?_⟩
    simpa using List.find?_some h

/-- Truncating a unit at radius R incurs mass deficit whose product with
R² is controlled by its original squared assignment cost. This includes
ties at the radius in the retained bundle. -/
theorem missing_mass (F : Finset X) (y d : X → ℚ) (R : ℚ)
    (hy : ∀ i ∈ F, 0 ≤ y i) (unit : ∑ i ∈ F,y i = 1) (hr : 0 ≤ R) :
    let P := F.filter (fun i => d i ≤ R)
    (1-∑ i ∈ P,y i)*R^2 ≤ ∑ i ∈ F,y i*(d i)^2 := by
  let P := F.filter (fun i => d i ≤ R)
  have sub : P ⊆ F := Finset.filter_subset _ _
  have left : 1-∑ i ∈ P,y i = ∑ i ∈ F \ P,y i := by
    linarith only [Finset.sum_sdiff sub (f:=y),unit]
  change (1-∑ i ∈ P,y i)*R^2 ≤ _
  rw [left,Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ F \ P, y i*(d i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨inF,out⟩ := Finset.mem_sdiff.mp hi
      have far : R < d i := by
        by_contra! h
        exact out (Finset.mem_filter.mpr ⟨inF,h⟩)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr far.le 2) (hy i inF)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun i hi _ => mul_nonneg (hy i hi) (sq_nonneg _)

omit [LinearOrder X] in
/-- Bundles from distinct representatives are disjoint in the common
facility metric, with their own nearest-other-representative radii. -/
theorem disjoint_bundles (Fs Ft : Finset X) (d : X → X → ℚ) (s t : X) (L S δ : ℚ)
    (ht : 0 < d s t) (hL : L ≤ d s t) (hS : S ≤ d s t) (hδ : 0 ≤ δ)
    (hsmall : 2*δ < 1) (tri : ∀ i, d s t ≤ d s i+d t i) :
    Disjoint (Fs.filter (fun i => d s i ≤ δ*L)) (Ft.filter (fun i => d t i ≤ δ*S)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have one := (Finset.mem_filter.mp hi).2
  have two := (Finset.mem_filter.mp hj).2
  nlinarith only [one,two,tri i,mul_le_mul_of_nonneg_left hL hδ,
    mul_le_mul_of_nonneg_left hS hδ,mul_lt_mul_of_pos_right hsmall ht]

#print axioms representative_for
#print axioms missing_mass
#print axioms disjoint_bundles
end KMeansGridBundles
