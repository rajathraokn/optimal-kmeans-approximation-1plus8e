import GridArithmetic

/-! Executable rational endpoint rounding for a linked block in GP.2--GP.4.
Coordinates are measured in units of their positive block weight, after
subtracting the lower grid endpoint. Thus the local box is [0, u i] and a
two-coordinate step preserves the sum exactly. -/
namespace KMeansLinkedGrid
open scoped BigOperators
variable {ι : Type*} [LinearOrder ι]
abbrev Point (ι : Type*) := ι → ℚ

def movable (S : Finset ι) (u x : Point ι) : Finset ι :=
  S.filter (fun i => 0 < x i ∧ x i < u i)

def fits (S : Finset ι) (u x : Point ι) : Prop :=
  ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ u i

def dir (i j k : ι) : ℚ := if k = i then 1 else if k = j then -1 else 0
def shift (x d : Point ι) (t : ℚ) : Point ι := fun i => x i + t*d i

def left (u x : Point ι) (i j : ι) : ℚ := -min (x i) (u j-x j)
def right (u x : Point ι) (i j : ι) : ℚ := min (u i-x i) (x j)

/-- Actual rational chord objective. The edge list may be directed; a sum
of repeated linear or off-diagonal monomials requires no consolidation. -/
structure Quadratic (ι : Type*) where
  constant : ℚ
  linear : List (ι × ℚ)
  cross : List (ι × ι × ℚ)

def Quadratic.eval (P : Quadratic ι) (x : Point ι) : ℚ :=
  P.constant + (P.linear.map (fun z => z.2*x z.1)).sum +
    (P.cross.map (fun z => z.2.2 * x z.1 * x z.2.1)).sum

def Quadratic.slope (P : Quadratic ι) (x d : Point ι) : ℚ :=
  (P.linear.map (fun z => z.2*d z.1)).sum +
    (P.cross.map (fun z => z.2.2*(d z.1*x z.2.1+x z.1*d z.2.1))).sum
def Quadratic.curvature (P : Quadratic ι) (d : Point ι) : ℚ :=
  (P.cross.map (fun z => z.2.2*d z.1*d z.2.1)).sum

omit [LinearOrder ι] in
private theorem lin_shift (l : List (ι × ℚ)) (x d : Point ι) (t : ℚ) :
    (l.map (fun z => z.2*shift x d t z.1)).sum =
    (l.map (fun z => z.2*x z.1)).sum + t*(l.map (fun z => z.2*d z.1)).sum := by
  induction l with
  | nil => simp
  | cons h l ih =>
    obtain ⟨i,a⟩ := h
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [shift]
    ring

omit [LinearOrder ι] in
private theorem cross_shift (l : List (ι × ι × ℚ)) (x d : Point ι) (t : ℚ) :
    (l.map (fun z => z.2.2*shift x d t z.1*shift x d t z.2.1)).sum =
    (l.map (fun z => z.2.2 * x z.1 * x z.2.1)).sum +
    t*(l.map (fun z => z.2.2*(d z.1*x z.2.1+x z.1*d z.2.1))).sum +
    t^2*(l.map (fun z => z.2.2*d z.1*d z.2.1)).sum := by
  induction l with
  | nil => simp
  | cons h l ih =>
    obtain ⟨i,j,a⟩ := h
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [shift]
    ring

omit [LinearOrder ι] in
theorem Quadratic.eval_shift (P : Quadratic ι) (x d : Point ι) (t : ℚ) :
    P.eval (shift x d t) = P.curvature d*t^2+P.slope x d*t+P.eval x := by
  unfold Quadratic.eval Quadratic.curvature Quadratic.slope
  rw [lin_shift,cross_shift]
  ring

/-- Only cross terms internal to the active linked block need nonnegative
coefficients. The diagonal terms have already been replaced by chords. -/
def Quadratic.admissible (P : Quadratic ι) (S : Finset ι) : Prop :=
  ∀ i j a, (i,j,a) ∈ P.cross → i ≠ j ∧ (i ∈ S → j ∈ S → 0 ≤ a)

theorem Quadratic.dir_curvature (P : Quadratic ι) (S : Finset ι) (ok : P.admissible S)
    (i j : ι) (hi : i ∈ S) (hj : j ∈ S) : P.curvature (dir i j) ≤ 0 := by
  unfold Quadratic.curvature
  have list_nonpos (l : List ℚ) (h : ∀ a ∈ l, a ≤ 0) : l.sum ≤ 0 := by
    induction l with
    | nil => simp
    | cons a l ih => exact add_nonpos (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
  apply list_nonpos
  intro v hv
  obtain ⟨⟨k,l,a⟩,hmem,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hne,hn⟩ := ok k l a hmem
  change a * dir i j k * dir i j l ≤ 0
  by_cases ki : k = i
  · subst k
    have li : l ≠ i := hne.symm
    by_cases lj : l = j
    · subst l
      simpa [dir,li] using hn hi hj
    · simp [dir,li,lj]
  by_cases kj : k = j
  · subst k
    have lj : l ≠ j := hne.symm
    by_cases li : l = i
    · subst l
      simpa [dir,ki] using hn hj hi
    · simp [dir,ki,li,lj]
  simp [dir,ki,kj]

def better (P : Quadratic ι) (x d : Point ι) (l r : ℚ) : Point ι :=
  if P.eval (shift x d l) ≤ P.eval (shift x d r) then shift x d l else shift x d r

omit [LinearOrder ι] in
theorem better_value (P : Quadratic ι) (x d : Point ι) {l r : ℚ}
    (hl : l < 0) (hr : 0 < r) (hc : P.curvature d ≤ 0) :
    P.eval (better P x d l r) ≤ P.eval x := by
  have cmp := KMeansGrid.linked_endpoint (P.curvature d : ℝ) (P.slope x d : ℝ)
    (P.eval x : ℝ) (l:ℝ) (r:ℝ) (by exact_mod_cast hc) (by exact_mod_cast hl) (by exact_mod_cast hr)
  have he : min (P.eval (shift x d l)) (P.eval (shift x d r)) ≤ P.eval x := by
    simp only [P.eval_shift]
    exact_mod_cast cmp
  unfold better
  split_ifs with h
  · simpa only [min_eq_left h] using he
  · simpa only [min_eq_right (le_of_not_ge h)] using he

def pairMove (P : Quadratic ι) (u x : Point ι) (i j : ι) : Point ι :=
  better P x (dir i j) (left u x i j) (right u x i j)

theorem pair_spec (P : Quadratic ι) (S : Finset ι) (u x : Point ι)
    (ok : P.admissible S) (hx : fits S u x) (i j : ι) (hij : i ≠ j)
    (hi : i ∈ movable S u x) (hj : j ∈ movable S u x) :
    let y := pairMove P u x i j
    fits S u y ∧ P.eval y ≤ P.eval x ∧ (∑ k ∈ S, y k) = ∑ k ∈ S, x k ∧
    (∀ k ∉ S, y k = x k) ∧ (movable S u y).card < (movable S u x).card := by
  obtain ⟨iS,il,ir⟩ := Finset.mem_filter.mp hi
  obtain ⟨jS,jl,jr⟩ := Finset.mem_filter.mp hj
  have hl : left u x i j < 0 := neg_neg_of_pos (lt_min il (sub_pos.mpr jr))
  have hr : 0 < right u x i j := lt_min (sub_pos.mpr ir) jl
  have decrease := better_value P x (dir i j) hl hr (P.dir_curvature S ok i j iS jS)
  let t := if P.eval (shift x (dir i j) (left u x i j)) ≤
      P.eval (shift x (dir i j) (right u x i j)) then left u x i j else right u x i j
  have alt : t = left u x i j ∨ t = right u x i j := by dsimp [t]; split <;> simp
  have ident : pairMove P u x i j = shift x (dir i j) t := by
    dsimp [pairMove,better,t]; split <;> rfl
  change fits S u _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,decrease,?_,?_,?_⟩ <;> rw [ident]
  · have tl : left u x i j ≤ t := alt.elim (fun h => h.ge) (fun h => by rw [h]; exact hl.le.trans hr.le)
    have tr : t ≤ right u x i j := alt.elim (fun h => by rw [h]; exact hl.le.trans hr.le) (fun h => h.le)
    change -min (x i) (u j-x j) ≤ t at tl
    change t ≤ min (u i-x i) (x j) at tr
    intro k hk
    by_cases ki : k=i
    · subst k
      simp [shift,dir]
      constructor <;> linarith only [tl,tr,min_le_left (x i) (u j-x j),min_le_left (u i-x i) (x j)]
    by_cases kj : k=j
    · subst k
      simp [shift,dir,ki]
      constructor <;> linarith only [tl,tr,min_le_right (x i) (u j-x j),min_le_right (u i-x i) (x j)]
    simpa [shift,dir,ki,kj] using hx k hk
  · have hdir : ∑ k ∈ S, dir i j k = (0:ℚ) := by
      have form (k : ι) : dir i j k = (if k=i then 1 else 0) - (if k=j then 1 else 0) := by
        by_cases ki : k=i <;> by_cases kj : k=j <;> simp_all [dir]
      simp only [form, Finset.sum_sub_distrib]
      simp [iS,jS]
    simp [shift,Finset.sum_add_distrib,← Finset.mul_sum,hdir]
  · intro k hk
    have ne1 : k ≠ i := fun e => hk (e ▸ iS)
    have ne2 : k ≠ j := fun e => hk (e ▸ jS)
    simp [shift,dir,ne1,ne2]
  · let y := shift x (dir i j) t
    have sub : movable S u y ⊆ movable S u x := by
      intro k hk
      by_cases ki : k=i
      · simpa [ki] using hi
      by_cases kj : k=j
      · simpa [kj] using hj
      simpa [movable,y,shift,dir,ki,kj] using hk
    have retired : i ∉ movable S u y ∨ j ∉ movable S u y := by
      rcases alt with he|he
      · by_cases h : x i ≤ u j-x j
        · left; simp [movable,y,shift,dir,he,left,min_eq_left h]
        · right; simp [movable,y,shift,dir,hij.symm,he,left,min_eq_right (le_of_not_ge h)]
      · by_cases h : u i-x i ≤ x j
        · left; simp [movable,y,shift,dir,he,right,min_eq_left h]
        · right; simp [movable,y,shift,dir,hij.symm,he,right,min_eq_right (le_of_not_ge h)]
    apply Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
    intro eq
    rcases retired with h|h
    · exact h (eq ▸ hi)
    · exact h (eq ▸ hj)

/-- Pick two distinct fractional indices deterministically in the index order. -/
def choosePair (F : Finset ι) : Option (ι × ι) :=
  if h : F.Nonempty then
    let i := F.min' h
    let G := F.erase i
    if h' : G.Nonempty then some (i,G.min' h') else none
  else none

private theorem choosePair_spec (F : Finset ι) :
    match choosePair F with
    | none => F.card ≤ 1
    | some (i,j) => i ∈ F ∧ j ∈ F ∧ i ≠ j := by
  by_cases h : F.Nonempty
  · simp only [choosePair,dif_pos h]
    by_cases h' : (F.erase (F.min' h)).Nonempty
    · simp only [dif_pos h']
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ((F.erase (F.min' h)).min'_mem h')
      exact ⟨F.min'_mem h,mem,ne.symm⟩
    · simp only [dif_neg h']
      have em := Finset.not_nonempty_iff_eq_empty.mp h'
      have count := Finset.card_erase_of_mem (F.min'_mem h)
      rw [em, Finset.card_empty] at count
      omega
  · simp [choosePair,h,Finset.not_nonempty_iff_eq_empty.mp h]

/-- At each step choose the cheaper of the two maximal feasible steps.
The fuel "size of block" suffices because every move retires a coordinate. -/
def run (P : Quadratic ι) (S : Finset ι) (u : Point ι) : ℕ → Point ι → Point ι
  | 0, x => x
  | n+1, x =>
    match choosePair (movable S u x) with
    | none => x
    | some (i,j) => run P S u n (pairMove P u x i j)

theorem run_spec (P : Quadratic ι) (S : Finset ι) (u : Point ι) (ok : P.admissible S)
    (fuel : ℕ) (x : Point ι) (hx : fits S u x) (hf : (movable S u x).card ≤ fuel+1) :
    let y := run P S u fuel x
    fits S u y ∧ P.eval y ≤ P.eval x ∧ (∑ k ∈ S, y k) = ∑ k ∈ S, x k ∧
    (∀ k ∉ S, y k = x k) ∧ (movable S u y).card ≤ 1 := by
  induction fuel generalizing x with
  | zero => exact ⟨hx, le_rfl, rfl, fun _ _ => rfl, hf⟩
  | succ n ih =>
    have H := choosePair_spec (movable S u x)
    cases h : choosePair (movable S u x) with
    | none =>
      simpa only [run,h] using And.intro hx (And.intro (le_refl (P.eval x))
        (And.intro (rfl : (∑ k ∈ S,x k) = ∑ k ∈ S,x k)
          (And.intro (show ∀ k ∉ S, x k = x k from fun _ _ => rfl) (by simpa [h] using H :
            (movable S u x).card ≤ 1))))
    | some ij =>
      obtain ⟨i,j⟩ := ij
      rw [h] at H
      obtain ⟨hy,cost,total,out,small⟩ := pair_spec P S u x ok hx i j H.2.2 H.1 H.2.1
      obtain ⟨hy',cost',total',out',single⟩ := ih _ hy (by omega)
      simp only [run,h]
      exact ⟨hy',cost'.trans cost,total'.trans total, fun k hk => (out' k hk).trans (out k hk),single⟩

def openBlock (P : Quadratic ι) (S : Finset ι) (u x : Point ι) := run P S u S.card x

theorem open_block (P : Quadratic ι) (S : Finset ι) (u x : Point ι)
    (ok : P.admissible S) (hx : fits S u x) :
    let y := openBlock P S u x
    fits S u y ∧ P.eval y ≤ P.eval x ∧ (∑ k ∈ S, y k) = ∑ k ∈ S, x k ∧
    (∀ k ∉ S, y k = x k) ∧ (movable S u y).card ≤ 1 :=
  run_spec P S u ok S.card x hx ((Finset.card_filter_le _ _).trans (Nat.le_succ _))

def axis (i k : ι) : ℚ := if k = i then 1 else 0

theorem Quadratic.axis_curvature (P : Quadratic ι) (S : Finset ι) (ok : P.admissible S)
    (i : ι) : P.curvature (axis i) = 0 := by
  unfold Quadratic.curvature
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨⟨k,l,a⟩,hm,rfl⟩ := List.mem_map.mp hv
  change a * axis i k * axis i l = 0
  by_cases hk : k=i
  · have hl : l ≠ i := fun e => (ok k l a hm).1 (hk.trans e.symm)
    simp [axis,hl]
  · simp [axis,hk]

def finish (P : Quadratic ι) (S : Finset ι) (u x : Point ι) : Point ι :=
  if h : (movable S u x).Nonempty then
    let i := (movable S u x).min' h
    better P x (axis i) (-x i) (u i-x i)
  else x

theorem finish_spec (P : Quadratic ι) (S : Finset ι) (u x : Point ι) (M : ℚ)
    (ok : P.admissible S) (hx : fits S u x) (hcard : (movable S u x).card ≤ 1)
    (hM : 0 < M) (hu : ∀ i ∈ S, u i ≤ M) :
    let y := finish P S u x
    fits S u y ∧ P.eval y ≤ P.eval x ∧ (movable S u y) = ∅ ∧
    (∀ k ∉ S, y k = x k) ∧ |(∑ k ∈ S, y k)-(∑ k ∈ S, x k)| < M := by
  by_cases h : (movable S u x).Nonempty
  · let i := (movable S u x).min' h
    have hi : i ∈ movable S u x := Finset.min'_mem _ _
    obtain ⟨hiS,hpos,hlt⟩ := Finset.mem_filter.mp hi
    let l := -x i
    let r := u i-x i
    let t := if P.eval (shift x (axis i) l) ≤ P.eval (shift x (axis i) r) then l else r
    have alt : t=l ∨ t=r := by dsimp [t]; split <;> simp
    have eq : finish P S u x = shift x (axis i) t := by
      simp only [finish,dif_pos h]
      dsimp only [better,t,i,l,r]; split <;> rfl
    have chosen : finish P S u x = better P x (axis i) l r := by simp [finish,h,i,l,r]
    have yi : shift x (axis i) t i = 0 ∨ shift x (axis i) t i = u i := by
      rcases alt with e|e
      · left; simp [shift,axis,e,l]
      · right; simp [shift,axis,e,r]
    have other (k : ι) (hk : k ≠ i) : shift x (axis i) t k = x k := by simp [shift,axis,hk]
    have nonneg : 0 ≤ u i := hpos.le.trans hlt.le
    change fits S u _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [eq]
      intro k hk
      by_cases ki : k=i
      · subst k
        rcases yi with yl|yr
        · simp [yl,nonneg]
        · simp [yr,nonneg]
      · rw [other k ki]
        exact hx k hk
    · rw [chosen]
      exact better_value P x (axis i) (neg_neg_of_pos hpos) (sub_pos.mpr hlt)
        (P.axis_curvature S ok i).le
    · rw [eq]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨kS,kl,kr⟩ := Finset.mem_filter.mp hk
      by_cases ki : k=i
      · subst k
        rcases yi with yl|yr <;> linarith
      · have hk' : k ∈ movable S u x := Finset.mem_filter.mpr ⟨kS, by rwa [other _ ki] at kl, by rwa [other _ ki] at kr⟩
        exact ki (Finset.card_le_one.mp hcard k hk' i hi)
    · rw [eq]
      intro k hk
      exact other k (fun e => hk (e ▸ hiS))
    · rw [eq]
      have hsum : ∑ k ∈ S, axis i k = 1 := by simp [axis,hiS]
      simp only [shift, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one, add_sub_cancel_left]
      obtain hl | hr := alt
      · rw [hl,abs_neg,abs_of_nonneg hpos.le]
        exact hlt.trans_le (hu i hiS)
      · rw [hr,abs_of_nonneg (sub_nonneg.mpr hlt.le)]
        linarith only [hpos, hu i hiS]
  · have hem := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [finish,h,hem,hM] using hx

def closeBlock (P : Quadratic ι) (S : Finset ι) (u x : Point ι) :=
  finish P S u (openBlock P S u x)

theorem closed_block (P : Quadratic ι) (S : Finset ι) (u x : Point ι) (M : ℚ)
    (ok : P.admissible S) (hx : fits S u x) (hM : 0 < M) (hu : ∀ i ∈ S, u i ≤ M) :
    let y := closeBlock P S u x
    fits S u y ∧ P.eval y ≤ P.eval x ∧ (movable S u y) = ∅ ∧
    (∀ k ∉ S, y k = x k) ∧ |(∑ k ∈ S, y k)-(∑ k ∈ S, x k)| < M := by
  obtain ⟨hy,cost,total,out,small⟩ := open_block P S u x ok hx
  obtain ⟨hz,cost',none,out',dist⟩ := finish_spec P S u _ M ok hy small hM hu
  rw [total] at dist
  exact ⟨hz,cost'.trans cost,none,fun k hk => (out' k hk).trans (out k hk),dist⟩

/-- The unit-weight closing blocks of Stage B have integral initial total.
Strict total error below one, integrality at every endpoint, and the initial
integer total force exact preservation. -/
theorem closing_unit_total (P : Quadratic ι) (S : Finset ι) (x : Point ι)
    (ok : P.admissible S) (hx : fits S (fun _ => 1) x)
    (n : ℤ) (total : (∑ i ∈ S, x i) = (n:ℚ)) :
    let y := closeBlock P S (fun _ => 1) x
    (∀ i ∈ S, y i = 0 ∨ y i = 1) ∧ (∑ i ∈ S, y i) = (n:ℚ) ∧ P.eval y ≤ P.eval x := by
  let y := closeBlock P S (fun _ => 1) x
  obtain ⟨hy,cost,none,_,changeTotal⟩ := closed_block P S (fun _ => 1) x 1 ok hx
    (by norm_num) (fun _ _ => le_rfl)
  have binary (i : ι) (hi : i ∈ S) : y i = 0 ∨ y i = 1 := by
    obtain ⟨lo,up⟩ := hy i hi
    by_contra! h
    have mem : i ∈ movable S (fun _ => 1) y :=
      Finset.mem_filter.mpr ⟨hi,lt_of_le_of_ne lo h.1.symm,lt_of_le_of_ne up h.2⟩
    rw [show movable S (fun _ => 1) y = ∅ from none] at mem
    exact Finset.notMem_empty _ mem
  have asCard : (∑ i ∈ S, y i) = ((S.filter (fun i => y i = 1)).card : ℚ) := by
    classical
    have unit (i : ι) (hi : i ∈ S) : y i = if y i = 1 then (1:ℚ) else 0 := by
      rcases binary i hi with h|h <;> simp [h]
    calc
      (∑ i ∈ S, y i) = ∑ i ∈ S, if y i = 1 then (1:ℚ) else 0 := Finset.sum_congr rfl unit
      _ = ((S.filter (fun i => y i = 1)).card : ℚ) := by simp [← Finset.sum_filter]
  change |(∑ k ∈ S,y k) - ∑ k ∈ S,x k| < 1 at changeTotal
  rw [total,asCard,abs_lt] at changeTotal
  obtain ⟨l,r⟩ := changeTotal
  have il : (-1:ℤ) < ((S.filter (fun i => y i = 1)).card : ℤ) - n := by exact_mod_cast l
  have ir : ((S.filter (fun i => y i = 1)).card : ℤ) - n < 1 := by exact_mod_cast r
  have eq : ((S.filter (fun i => y i = 1)).card : ℤ) = n := by omega
  exact ⟨binary,asCard.trans (by exact_mod_cast eq),cost⟩

#print axioms closing_unit_total
#print axioms closed_block
#print axioms open_block
end KMeansLinkedGrid
