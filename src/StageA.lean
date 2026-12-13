import ChordObjective
import SpecialStar

/-! The three blocks of Stage A, in normalized coordinates. The zero
signed-weight coordinates may also be rounded in one closing unit block:
every Stage A squared term has coefficients of one sign across its entire
support, so the resulting pair moves are admissible. -/
namespace KMeansStageA
open KMeansLinkedGrid KMeansBundleClosing KMeansChordObjective
open scoped BigOperators
variable {ι : Type*} [LinearOrder ι]

def rounded (P : Quadratic ι) (positive free negative : Finset ι) (u x : Point ι) :=
  openBlock P negative u (closeBlock P free u (closeBlock P positive u x))

omit [LinearOrder ι] in
private theorem fixed_end (S : Finset ι) (u y : Point ι) (within : fits S u y)
    (none : movable S u y=∅) (i : ι) (hi : i ∈ S) : y i=0 ∨ y i=u i := by
  obtain ⟨lo,up⟩ := within i hi
  by_contra! h
  have v : i ∈ movable S u y :=
    Finset.mem_filter.mpr ⟨hi,lt_of_le_of_ne lo h.1.symm,lt_of_le_of_ne up h.2⟩
  rw [none] at v
  exact Finset.notMem_empty _ v

theorem normalized (P : Quadratic ι) (A B N : Finset ι) (u x : Point ι)
    (ab : Disjoint A B) (an : Disjoint A N) (bn : Disjoint B N)
    (pa : P.admissible A) (pb : P.admissible B) (pn : P.admissible N)
    (xa : fits A u x) (xb : fits B u x) (xn : fits N u x)
    (wa : ∀ i ∈ A,u i≤1) (wb : ∀ i ∈ B,u i≤1) :
    let y := rounded P A B N u x
    (∀ i ∈ A ∪ B,y i=0 ∨ y i=u i) ∧
    |(∑ i ∈ A,y i)-(∑ i ∈ A,x i)|<1 ∧
    (∑ i ∈ N,y i)=(∑ i ∈ N,x i) ∧ (movable N u y).card≤1 ∧
    fits N u y ∧ P.eval y≤P.eval x ∧ (∀ i ∉ (A ∪ B ∪ N),y i=x i) := by
  let a := closeBlock P A u x
  let b := closeBlock P B u a
  let n := openBlock P N u b
  obtain ⟨ba,downA,emptyA,offA,drift⟩ := closed_block P A u x 1 pa xa (by norm_num) wa
  have aB (i : ι) (hi : i ∈ B) : a i=x i := offA i (fun h => Finset.disjoint_left.mp ab h hi)
  have aN (i : ι) (hi : i ∈ N) : a i=x i := offA i (fun h => Finset.disjoint_left.mp an h hi)
  have boundB : fits B u a := fun i hi => (aB i hi).symm ▸ xb i hi
  obtain ⟨bb,downB,emptyB,offB,_⟩ := closed_block P B u a 1 pb boundB (by norm_num) wb
  have bA (i : ι) (hi : i ∈ A) : b i=a i := offB i (fun h => Finset.disjoint_left.mp ab hi h)
  have bN (i : ι) (hi : i ∈ N) : b i=x i := (offB i (fun h => Finset.disjoint_left.mp bn h hi)).trans (aN i hi)
  obtain ⟨bn',downN,totalN,offN,one⟩ := open_block P N u b pn (fun i hi => (bN i hi).symm ▸ xn i hi)
  have nA (i : ι) (hi : i ∈ A) : n i=a i := (offN i (fun h => Finset.disjoint_left.mp an hi h)).trans (bA i hi)
  have nB (i : ι) (hi : i ∈ B) : n i=b i := offN i (fun h => Finset.disjoint_left.mp bn hi h)
  refine ⟨?_,?_,totalN.trans (Finset.sum_congr rfl bN),one,bn',downN.trans (downB.trans downA),?_⟩
  · intro i hi
    change n i=0 ∨ n i=u i
    rcases Finset.mem_union.mp hi with h|h
    · exact (nA i h).symm ▸ fixed_end _ _ _ ba emptyA i h
    · exact (nB i h).symm ▸ fixed_end _ _ _ bb emptyB i h
  · change |(∑ i ∈ A,n i)-∑ i ∈ A,x i|<1
    rw [Finset.sum_congr rfl nA]
    exact drift
  · intro i out
    have hh := Finset.notMem_union.mp out
    have h := Finset.notMem_union.mp hh.1
    exact (offN i hh.2).trans ((offB i h.2).trans (offA i h.1))

def width (β q : Point ι) : Point ι := fun i => β i*intervalWidth q i
def start (β q : Point ι) : Point ι := fun i => β i*remainder q i
def raw (β q y : Point ι) : Point ι := fun i => (⌊q i⌋₊ : ℕ)+y i/β i

theorem normalized_weighted (base : Quadratic ι) (ts : List (Term ι)) (A B N : Finset ι) (β q : Point ι)
    (ab : Disjoint A B) (an : Disjoint A N) (bn : Disjoint B N)
    (hβ : ∀ i ∈ A ∪ B ∪ N,0<β i) (unit : ∀ i ∈ A ∪ B,β i=1)
    (hq : ∀ i ∈ A ∪ B ∪ N,0≤q i)
    (baseOk : ∀ S ∈ [A,B,N],base.admissible S)
    (terms : ∀ t ∈ ts, 0≤t.weight ∧ t.indices.Nodup ∧ ∀ i ∈ t.indices,∀ j ∈ t.indices,0≤t.coeff i*t.coeff j) :
    let u := width β q
    let x := start β q
    let P := aggregate u base ts
    let y := rounded P A B N u x
    (∀ i ∈ A∪B,y i=0 ∨ y i=u i) ∧
    |(∑ i ∈ A,y i)-(∑ i ∈ A,x i)|<1 ∧
    (∑ i ∈ N,y i)=(∑ i ∈ N,x i) ∧ (movable N u y).card≤1 ∧ fits N u y ∧ P.eval y≤P.eval x := by
  let E := A∪B∪N
  let u := width β q
  let x := start β q
  let P := aggregate u base ts
  let y := rounded P A B N u x
  have inA {i : ι} (h : i ∈ A) : i ∈ E := Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have inB {i : ι} (h : i ∈ B) : i ∈ E := Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have inN {i : ι} (h : i ∈ N) : i ∈ E := Finset.mem_union_right _ h
  have adm (S : Finset ι) (hs : S ∈ [A,B,N]) : P.admissible S :=
    admissible_aggregate _ base ts S (baseOk S hs) (fun t ht =>
      ⟨(terms t ht).1,(terms t ht).2.1,fun i hi j hj _ _ => (terms t ht).2.2 i hi j hj⟩)
  have baseWidth (i : ι) : intervalWidth q i≤1 := by dsimp [intervalWidth]; split <;> norm_num
  have box (i : ι) (hi : i ∈ E) : 0≤x i ∧ x i≤u i := by
    have pos := (hβ i hi).le
    have floor := Nat.floor_le (hq i hi)
    refine ⟨mul_nonneg pos (sub_nonneg.mpr floor),mul_le_mul_of_nonneg_left ?_ pos⟩
    dsimp only [remainder,intervalWidth]
    split
    · rename_i e; rw [e]; simp
    · linarith only [Nat.lt_floor_add_one (q i)]
  have wd (i : ι) (hi : i ∈ A∪B) : u i≤1 := by simpa only [u,width,unit i hi,one_mul] using baseWidth i
  obtain ⟨ends,err,neg,one,fit,down,_⟩ := normalized P A B N u x ab an bn (adm _ (by simp))
    (adm _ (by simp)) (adm _ (by simp)) (fun i h => box i (inA h)) (fun i h => box i (inB h))
    (fun i h => box i (inN h)) (fun i h => wd i (Finset.mem_union_left _ h)) (fun i h => wd i (Finset.mem_union_right _ h))
  exact ⟨ends,err,neg,one,fit,down⟩

theorem weighted (base : Quadratic ι) (ts : List (Term ι)) (A B N : Finset ι) (β q : Point ι)
    (ab : Disjoint A B) (an : Disjoint A N) (bn : Disjoint B N)
    (hβ : ∀ i ∈ A ∪ B ∪ N,0<β i) (unit : ∀ i ∈ A ∪ B,β i=1)
    (hq : ∀ i ∈ A ∪ B ∪ N,0≤q i)
    (baseOk : ∀ S ∈ [A,B,N],base.admissible S)
    (terms : ∀ t ∈ ts, 0≤t.weight ∧ t.indices.Nodup ∧ ∀ i ∈ t.indices,∀ j ∈ t.indices,0≤t.coeff i*t.coeff j) :
    let u := width β q
    let x := start β q
    let P := aggregate u base ts
    let y := rounded P A B N u x
    let X := raw β q y
    (∀ i ∈ A ∪ B,X i=(⌊q i⌋₊ : ℕ) ∨ X i=(⌈q i⌉₊ : ℕ)) ∧
    |(∑ i ∈ A,X i)-(∑ i ∈ A,q i)|<1 ∧
    (∑ i ∈ N,β i*X i)=(∑ i ∈ N,β i*q i) ∧ (movable N u y).card≤1 ∧
    actual base ts y+variance u ts y≤actual base ts x+variance u ts x := by
  let E := A∪B∪N
  let u := width β q
  let x := start β q
  let P := aggregate u base ts
  let y := rounded P A B N u x
  let X := raw β q y
  have inA {i : ι} (h : i ∈ A) : i ∈ E := Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have inN {i : ι} (h : i ∈ N) : i ∈ E := Finset.mem_union_right _ h
  obtain ⟨ends,err,neg,one,_,down⟩ :=
    normalized_weighted base ts A B N β q ab an bn hβ unit hq baseOk terms
  have rawEq (i : ι) (hi : i ∈ E) : β i*X i=β i*(⌊q i⌋₊ : ℕ)+y i := by
    dsimp [X,raw]; field_simp [(hβ i hi).ne']
  have startEq (i : ι) : β i*q i=β i*(⌊q i⌋₊ : ℕ)+x i := by dsimp [x,start,remainder]; ring
  refine ⟨?_,?_,?_,one,?_⟩
  · intro i hi
    have hiE : i ∈ E := Finset.mem_union_left _ hi
    have eq := rawEq i hiE
    rw [unit i hi,one_mul,one_mul] at eq
    rcases (show y i=0 ∨ y i=u i from ends i hi) with e|e
    · left; exact eq.trans (by simp [e])
    · have value : y i=intervalWidth q i := e.trans (by simp only [u,width,unit i hi,one_mul])
      by_cases integral : q i=(⌊q i⌋₊ : ℕ)
      · left; exact eq.trans (by rw [value,show intervalWidth q i=0 from if_pos integral,add_zero])
      · right
        have high : ⌈q i⌉₊=⌊q i⌋₊+1 := by
          apply le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one (q i)).le))
          have lt := (lt_of_le_of_ne (Nat.floor_le (hq i hiE)) (Ne.symm integral)).trans_le (Nat.le_ceil _)
          exact_mod_cast (show ⌊q i⌋₊<⌈q i⌉₊ by exact_mod_cast lt)
        exact eq.trans (by rw [value,show intervalWidth q i=1 from if_neg integral,high]; norm_cast)
  · have eq1 (i : ι) (hi : i ∈ A) : X i=(⌊q i⌋₊ : ℕ)+y i := by
      simpa only [unit i (Finset.mem_union_left _ hi),one_mul] using rawEq i (inA hi)
    have eq2 (i : ι) (hi : i ∈ A) : q i=(⌊q i⌋₊ : ℕ)+x i := by
      simpa only [unit i (Finset.mem_union_left _ hi),one_mul] using startEq i
    change |(∑ i ∈ A,X i)-∑ i ∈ A,q i|<1
    rw [Finset.sum_congr rfl eq1,Finset.sum_congr rfl eq2,Finset.sum_add_distrib,Finset.sum_add_distrib,add_sub_add_left_eq_sub]
    exact err
  · rw [Finset.sum_congr rfl (fun i hi => rawEq i (inN hi)),Finset.sum_congr rfl (fun i _ => startEq i),
      Finset.sum_add_distrib,Finset.sum_add_distrib,neg]
  · simpa only [P,eval_aggregate] using down

#print axioms weighted
end KMeansStageA
