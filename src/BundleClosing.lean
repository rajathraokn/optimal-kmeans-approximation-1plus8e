import LinkedRounding

/-! The complete sequential unit-weight block rounding of Stage B,
including singleton coordinate intervals and integral bundle quotas. -/
namespace KMeansBundleClosing

open KMeansLinkedGrid
open scoped BigOperators

variable {ι : Type*} [LinearOrder ι]

theorem close_binary (P : Quadratic ι) (S : Finset ι) (u x : Point ι)
    (ok : P.admissible S) (hx : fits S u x) (width : ∀ i ∈ S, u i = 0 ∨ u i = 1)
    (n : ℤ) (mass : (∑ i ∈ S, x i) = (n:ℚ)) :
    let y := closeBlock P S u x
    (∀ i ∈ S, y i = 0 ∨ y i = u i) ∧ (∑ i ∈ S,y i) = ∑ i ∈ S,x i ∧
      P.eval y ≤ P.eval x ∧ (∀ i ∉ S, y i = x i) := by
  let y := closeBlock P S u x
  have maxWidth (i : ι) (hi : i ∈ S) : u i ≤ 1 := by rcases width i hi with h|h <;> simp [h]
  obtain ⟨hy,cost,none,out,small⟩ := closed_block P S u x 1 ok hx (by norm_num) maxWidth
  have endpt (i : ι) (hi : i ∈ S) : y i = 0 ∨ y i = u i := by
    obtain ⟨lo,up⟩ := hy i hi
    by_contra! h
    have mem : i ∈ movable S u y :=
      Finset.mem_filter.mpr ⟨hi,lt_of_le_of_ne lo h.1.symm,lt_of_le_of_ne up h.2⟩
    rw [show movable S u y = ∅ from none] at mem
    exact Finset.notMem_empty _ mem
  have binary (i : ι) (hi : i ∈ S) : y i = 0 ∨ y i = 1 := by
    obtain z|top := endpt i hi
    · exact Or.inl z
    · rw [top]
      exact width i hi
  have asCard : (∑ i ∈ S, y i) = ((S.filter (fun i => y i = 1)).card : ℚ) := by
    calc
      _ = ∑ i ∈ S, if y i = 1 then (1:ℚ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rcases binary i hi with h|h <;> simp [h]
      _ = _ := by simp [← Finset.sum_filter]
  change |(∑ k ∈ S,y k) - ∑ k ∈ S,x k| < 1 at small
  rw [mass,asCard,abs_lt] at small
  obtain ⟨l,r⟩ := small
  have il : (-1:ℤ) < ((S.filter (fun i => y i = 1)).card : ℤ)-n := by exact_mod_cast l
  have ir : ((S.filter (fun i => y i = 1)).card : ℤ)-n < 1 := by exact_mod_cast r
  have eq : ((S.filter (fun i => y i = 1)).card : ℤ) = n := by omega
  exact ⟨endpt,asCard.trans ((by exact_mod_cast eq : ((S.filter (fun i => y i=1)).card : ℚ) = n).trans mass.symm),cost,out⟩

def closeAll (P : Quadratic ι) (u : Point ι) : List (Finset ι) → Point ι → Point ι
  | [], x => x
  | S :: tail, x => closeAll P u tail (closeBlock P S u x)

theorem close_all (P : Quadratic ι) (u : Point ι) (blocks : List (Finset ι)) (x : Point ι)
    (disj : blocks.Pairwise Disjoint)
    (good : ∀ S ∈ blocks, P.admissible S ∧ fits S u x ∧ (∀ i ∈ S, u i = 0 ∨ u i = 1) ∧
      ∃ n : ℤ, (∑ i ∈ S,x i) = (n:ℚ)) :
    let y := closeAll P u blocks x
    (∀ S ∈ blocks, (∀ i ∈ S, y i = 0 ∨ y i = u i) ∧ (∑ i ∈ S,y i) = ∑ i ∈ S,x i) ∧
      P.eval y ≤ P.eval x ∧ ∀ i, (∀ S ∈ blocks, i ∉ S) → y i=x i := by
  induction blocks generalizing x with
  | nil => simp [closeAll]
  | cons S tail ih =>
    obtain ⟨apart,paired⟩ := List.pairwise_cons.mp disj
    obtain ⟨ok,box,wid,n,total⟩ := good S (by simp)
    let z := closeBlock P S u x
    obtain ⟨ends,kept,down,out⟩ := close_binary P S u x ok box wid n total
    have stay (T : Finset ι) (mem : T ∈ tail) (i : ι) (hi : i ∈ T) : z i=x i :=
      out i (fun h => Finset.disjoint_left.mp (apart T mem) h hi)
    have equal (T : Finset ι) (mem : T ∈ tail) : (∑ i ∈ T,z i) = ∑ i ∈ T, x i :=
      Finset.sum_congr rfl (stay T mem)
    have rest (T : Finset ι) (mem : T ∈ tail) : P.admissible T ∧ fits T u z ∧
        (∀ i ∈ T, u i = 0 ∨ u i = 1) ∧ ∃ n : ℤ, (∑ i ∈ T,z i) = (n:ℚ) := by
      obtain ⟨ok',box',width,n',mass⟩ := good T (List.mem_cons_of_mem _ mem)
      exact ⟨ok',fun i hi => (stay T mem i hi).symm ▸ box' i hi,width,n',(equal T mem).trans mass⟩
    obtain ⟨binary,cost,fixed⟩ := ih z paired rest
    have hold (i : ι) (hi : i ∈ S) : closeAll P u tail z i=z i :=
      fixed i fun T mem h => Finset.disjoint_left.mp (apart T mem) hi h
    refine ⟨?_,cost.trans down,?_⟩
    · intro T ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact ⟨fun i hi => (hold i hi).symm ▸ ends i hi,(Finset.sum_congr rfl hold).trans kept⟩
      · exact ⟨(binary T mem).1,(binary T mem).2.trans (equal T mem)⟩
    · intro i absent
      exact (fixed i (fun T h => absent T (List.mem_cons_of_mem _ h))).trans (out i (absent S (by simp)))

def remainder (q : Point ι) : Point ι := fun i => q i - (⌊q i⌋₊ : ℕ)
def intervalWidth (q : Point ι) : Point ι := fun i => if q i = (⌊q i⌋₊ : ℕ) then 0 else 1

def roundedCounts (P : Quadratic ι) (blocks : List (Finset ι)) (q : Point ι) : ι → ℕ :=
  let y := closeAll P (intervalWidth q) blocks (remainder q)
  fun i => ⌊q i⌋₊ + if y i = 1 then 1 else 0

/-- Each rounded count is a floor or ceiling of its own original count,
including for zero-width intervals. All bundle totals are preserved and
the normalized full chord objective never increases. -/
theorem round_counts (P : Quadratic ι) (blocks : List (Finset ι)) (q : Point ι)
    (disj : blocks.Pairwise Disjoint) (pos : ∀ S ∈ blocks, ∀ i ∈ S, 0 ≤ q i)
    (good : ∀ S ∈ blocks, P.admissible S)
    (mass : ∀ S ∈ blocks, ∃ n : ℕ, (∑ i ∈ S,q i) = (n:ℚ)) :
    let y := closeAll P (intervalWidth q) blocks (remainder q)
    let n := roundedCounts P blocks q
    (∀ S ∈ blocks, (∀ i ∈ S, (n i : ℚ) = (⌊q i⌋₊ : ℕ)+y i ∧
      (n i = ⌊q i⌋₊ ∨ n i = ⌈q i⌉₊)) ∧ (∑ i ∈ S,(n i : ℚ)) = ∑ i ∈ S,q i) ∧
      P.eval y ≤ P.eval (remainder q) := by
  let y := closeAll P (intervalWidth q) blocks (remainder q)
  let n := roundedCounts P blocks q
  have w (i : ι) : intervalWidth q i = 0 ∨ intervalWidth q i=1 := by
    dsimp [intervalWidth]; split <;> simp
  have box (S : Finset ι) (hs : S ∈ blocks) : fits S (intervalWidth q) (remainder q) := by
    intro i hi
    have fl := Nat.floor_le (pos S hs i hi)
    have upper := Nat.lt_floor_add_one (q i)
    dsimp [remainder,intervalWidth]
    split <;> rename_i eq
    · rw [eq]; simp
    · constructor <;> linarith
  have totals (S : Finset ι) (hs : S ∈ blocks) : ∃ n : ℤ, (∑ i ∈ S,remainder q i) = (n:ℚ) := by
    obtain ⟨n,h⟩ := mass S hs
    refine ⟨(n:ℤ)-(∑ i ∈ S,⌊q i⌋₊ : ℕ),?_⟩
    simp [remainder,Finset.sum_sub_distrib,h]
  obtain ⟨bh,down,_⟩ := close_all P (intervalWidth q) blocks (remainder q) disj
    (fun S hs => ⟨good S hs,box S hs,fun i _ => w i,totals S hs⟩)
  refine ⟨?_,down⟩
  intro S hs
  obtain ⟨ends,kept⟩ := bh S hs
  have result (i : ι) (hi : i ∈ S) : (n i : ℚ) = (⌊q i⌋₊ : ℕ)+y i ∧
      (n i = ⌊q i⌋₊ ∨ n i = ⌈q i⌉₊) := by
    have endpt : y i = 0 ∨ y i = intervalWidth q i := ends i hi
    by_cases zero : y i=0
    · have eq : n i=⌊q i⌋₊ := by simp [n,roundedCounts,show closeAll P (intervalWidth q) blocks (remainder q) i=0 from zero]
      exact ⟨by simp [eq,zero],Or.inl eq⟩
    · have oneEnd := endpt.resolve_left zero
      have frac : q i ≠ (⌊q i⌋₊ : ℕ) := by
        intro h
        exact zero (oneEnd.trans (by exact if_pos h))
      have ceilEq : ⌈q i⌉₊ = ⌊q i⌋₊+1 := by
        have low := Nat.floor_le (pos S hs i hi)
        have strict := lt_of_le_of_ne low (Ne.symm frac)
        apply le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one (q i)).le))
        have above := strict.trans_le (Nat.le_ceil (q i))
        exact_mod_cast (show ⌊q i⌋₊ < ⌈q i⌉₊ by exact_mod_cast above)
      have yi : y i = 1 := oneEnd.trans (by exact if_neg frac)
      have eq : n i=⌊q i⌋₊+1 := by simp [n,roundedCounts,show closeAll P (intervalWidth q) blocks (remainder q) i=1 from yi]
      exact ⟨by simp [eq,yi],Or.inr (eq.trans ceilEq.symm)⟩
  refine ⟨result,?_⟩
  calc
    _ = ∑ i ∈ S, ((⌊q i⌋₊ : ℚ)+y i) := Finset.sum_congr rfl fun i hi => (result i hi).1
    _ = _ := by
      rw [Finset.sum_add_distrib,show (∑ i ∈ S,y i) = ∑ i ∈ S,remainder q i from kept]
      simp [remainder,Finset.sum_sub_distrib]

#print axioms round_counts
end KMeansBundleClosing
