import BundleClosing

/-! The normalized chord polynomial for the squared affine terms in
both grid objectives. The coefficient constructor works over rationals and
keeps the input order, including for arbitrarily overlapping client lists. -/
namespace KMeansChordObjective
open KMeansLinkedGrid KMeansBundleClosing
open scoped BigOperators
variable {ι : Type*}

def plus (P R : Quadratic ι) : Quadratic ι :=
  ⟨P.constant+R.constant,P.linear++R.linear,P.cross++R.cross⟩

def scale (w : ℚ) (P : Quadratic ι) : Quadratic ι :=
  ⟨w*P.constant,P.linear.map (fun p => (p.1,w*p.2)),P.cross.map (fun p => (p.1,p.2.1,w*p.2.2))⟩

theorem eval_plus (P R : Quadratic ι) (x : Point ι) : (plus P R).eval x=P.eval x+R.eval x := by
  simp [plus,Quadratic.eval]; ring

private theorem factor (l : List α) (w : ℚ) (f : α → ℚ) :
    (l.map (fun i => w*f i)).sum=w*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem eval_scale (w : ℚ) (P : Quadratic ι) (x : Point ι) : (scale w P).eval x=w*P.eval x := by
  simp only [scale,Quadratic.eval,List.map_map,Function.comp_def,mul_assoc,factor,mul_add]

def affineValue (a x : Point ι) (l : List ι) : ℚ := (l.map (fun i => a i*x i)).sum

def error (u a x : Point ι) (l : List ι) : ℚ :=
  (l.map (fun i => (a i)^2*x i*(u i-x i))).sum

/-- Build the chord of (c + Σ aᵢ xᵢ)². Chord interpolation replaces xᵢ²
by uᵢ xᵢ. The recursion emits each unordered distinct pair once. -/
def square (u a : Point ι) (c : ℚ) : List ι → Quadratic ι
  | [] => ⟨c^2,[],[]⟩
  | i :: l =>
    let P := square u a c l
    ⟨P.constant,(i,2*c*a i+(a i)^2*u i)::P.linear,
      l.map (fun j => (i,j,2*a i*a j)) ++ P.cross⟩

theorem eval_square (u a x : Point ι) (c : ℚ) (l : List ι) :
    (square u a c l).eval x=(c+affineValue a x l)^2+error u a x l := by
  induction l with
  | nil => simp [square,Quadratic.eval,affineValue,error]
  | cons i l ih =>
    have cross : (l.map (fun j => 2*a i*a j*x i*x j)).sum =
        (2*a i*x i)*affineValue a x l := by
      calc
        _ = (l.map (fun j => (2*a i*x i)*(a j*x j))).sum := by congr 1; apply List.map_congr_left; intro j _; ring
        _ = _ := factor l _ _
    simp only [square, Quadratic.eval,List.map_cons,List.map_append,List.map_map,Function.comp_def,
      List.sum_cons,List.sum_append,cross] at ⊢
    change _ = (c+(a i*x i+affineValue a x l))^2+((a i)^2*x i*(u i-x i)+error u a x l)
    unfold Quadratic.eval at ih
    linarith only [ih,show (c+(a i*x i+affineValue a x l))^2+
      ((a i)^2*x i*(u i-x i)+error u a x l) =
      ((c+affineValue a x l)^2+error u a x l)+(2*c*a i+(a i)^2*u i)*x i+
      2*a i*x i*affineValue a x l by ring]

theorem admissible_plus (P R : Quadratic ι) (S : Finset ι) (h : P.admissible S) (k : R.admissible S) :
    (plus P R).admissible S := by
  intro i j w mem
  exact (List.mem_append.mp mem).elim (h i j w) (k i j w)

theorem admissible_scale (w : ℚ) (P : Quadratic ι) (S : Finset ι) (hw : 0 ≤ w)
    (h : P.admissible S) : (scale w P).admissible S := by
  intro i j b mem
  obtain ⟨⟨k,t,v⟩,hm,e⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  obtain ⟨different,nn⟩ := h k t v hm
  exact ⟨different,fun hi hj => mul_nonneg hw (nn hi hj)⟩

theorem admissible_square (u a : Point ι) (c : ℚ) (S : Finset ι) (l : List ι)
    (distinct : l.Nodup) (hs : ∀ i ∈ l, ∀ j ∈ l, i ∈ S → j ∈ S → 0 ≤ a i*a j) :
    (square u a c l).admissible S := by
  induction l with
  | nil => simp [Quadratic.admissible,square]
  | cons i l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    intro k j v hm
    rcases List.mem_append.mp hm with mem|mem
    · obtain ⟨t,mt,e⟩ := List.mem_map.mp mem
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
      refine ⟨fun h => fresh (h ▸ mt),?_⟩
      intro hi ht
      have prod := hs i (by simp) t (by simp [mt]) hi ht
      linarith only [prod]
    · exact ih nd (fun k hk j hj => hs k (by simp [hk]) j (by simp [hj])) k j v mem

/-- General Stage A/B format. An arbitrary affine base plus a finite sum
of nonnegatively weighted squares with same-sign coefficients inside each
processed block. -/
structure Term (ι : Type*) where
  weight : ℚ
  shift : ℚ
  coeff : Point ι
  indices : List ι

def aggregate (u : Point ι) (base : Quadratic ι) : List (Term ι) → Quadratic ι
  | [] => base
  | t :: ts => plus (scale t.weight (square u t.coeff t.shift t.indices)) (aggregate u base ts)

def actual (base : Quadratic ι) (ts : List (Term ι)) (x : Point ι) : ℚ :=
  base.eval x + (ts.map (fun t => t.weight*(t.shift+affineValue t.coeff x t.indices)^2)).sum

def variance (u : Point ι) (ts : List (Term ι)) (x : Point ι) : ℚ :=
  (ts.map (fun t => t.weight*error u t.coeff x t.indices)).sum

theorem eval_aggregate (u : Point ι) (base : Quadratic ι) (ts : List (Term ι)) (x : Point ι) :
    (aggregate u base ts).eval x=actual base ts x+variance u ts x := by
  induction ts with
  | nil => simp [aggregate,actual,variance]
  | cons t ts ih =>
    rw [aggregate,eval_plus,eval_scale,eval_square,ih]
    simp only [actual,variance,List.map_cons,List.sum_cons]
    ring

theorem admissible_aggregate (u : Point ι) (base : Quadratic ι) (ts : List (Term ι)) (S : Finset ι)
    (hb : base.admissible S) (ht : ∀ t ∈ ts, 0 ≤ t.weight ∧ t.indices.Nodup ∧
      ∀ i ∈ t.indices, ∀ j ∈ t.indices, i ∈ S → j ∈ S → 0 ≤ t.coeff i*t.coeff j) :
    (aggregate u base ts).admissible S := by
  induction ts with
  | nil => exact hb
  | cons t ts ih =>
    obtain ⟨hw,nd,product⟩ := ht t (by simp)
    exact admissible_plus _ _ S (admissible_scale _ _ S hw (admissible_square _ _ _ S _ nd product))
      (ih fun t h => ht t (by simp [h]))

variable [LinearOrder ι]

/-- Rounding all Stage B bundles pays exactly the initial chord variance in
the upper bound. Only coordinates used by a square must lie in a bundle. -/
theorem round_actual (blocks : List (Finset ι)) (q : Point ι) (base : Quadratic ι) (ts : List (Term ι))
    (disj : blocks.Pairwise Disjoint) (pos : ∀ S ∈ blocks, ∀ i ∈ S, 0 ≤ q i)
    (mass : ∀ S ∈ blocks, ∃ n : ℕ, (∑ i ∈ S,q i) = (n:ℚ))
    (hb : ∀ S ∈ blocks, base.admissible S)
    (ht : ∀ S ∈ blocks, ∀ t ∈ ts, 0 ≤ t.weight ∧ t.indices.Nodup ∧
      ∀ i ∈ t.indices, ∀ j ∈ t.indices, i ∈ S → j ∈ S → 0 ≤ t.coeff i*t.coeff j)
    (covers : ∀ t ∈ ts, ∀ i ∈ t.indices, ∃ S ∈ blocks, i ∈ S) :
    let u := intervalWidth q
    let P := aggregate u base ts
    let y := closeAll P u blocks (remainder q)
    let n := roundedCounts P blocks q
    (∀ S ∈ blocks, (∀ i ∈ S, (n i : ℚ) = (⌊q i⌋₊ : ℕ)+y i ∧
      (n i = ⌊q i⌋₊ ∨ n i = ⌈q i⌉₊)) ∧ (∑ i ∈ S,(n i : ℚ)) = ∑ i ∈ S,q i) ∧
      actual base ts y ≤ actual base ts (remainder q)+variance u ts (remainder q) := by
  let u := intervalWidth q
  let P := aggregate u base ts
  let y := closeAll P u blocks (remainder q)
  obtain ⟨out,cost⟩ := round_counts P blocks q disj pos
    (fun S hs => admissible_aggregate u base ts S (hb S hs) (ht S hs)) mass
  have ends (i : ι) (S : Finset ι) (hs : S ∈ blocks) (hi : i ∈ S) : y i=0 ∨ y i=u i := by
    obtain ⟨eq,alt⟩ := (out S hs).1 i hi
    by_cases zero : y i=0
    · exact Or.inl zero
    · right
      have defn : (roundedCounts P blocks q i : ℚ) = (⌊q i⌋₊ : ℕ)+(if y i=1 then 1 else 0 : ℚ) := by
        dsimp [roundedCounts,y,u,P]
        split <;> simp
      have yi : y i=1 := by
        by_contra h
        rw [if_neg h] at defn
        exact zero (by linarith only [eq,defn])
      have frac : q i ≠ (⌊q i⌋₊ : ℕ) := by
        intro e
        have ceil : ⌈q i⌉₊ = ⌊q i⌋₊ := by rw [e]; exact Nat.ceil_natCast _
        have same := alt.elim id (fun e => e.trans ceil)
        change (roundedCounts P blocks q i : ℚ) = (⌊q i⌋₊ : ℕ)+y i at eq
        rw [same,yi] at eq
        linarith
      exact yi.trans (if_neg frac).symm
  have noError : variance u ts y=0 := by
    unfold variance
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hz
    suffices error u t.coeff y t.indices=0 by simp [this]
    apply List.sum_eq_zero
    intro b hb'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb'
    obtain ⟨S,hs,im⟩ := covers t hm i hi
    rcases ends i S hs im with h|h <;> simp [h]
  change P.eval y ≤ P.eval (remainder q) at cost
  change (∀ _ _ , _) ∧ actual base ts y ≤ _
  refine ⟨out,?_⟩
  simpa only [P,eval_aggregate,noError,add_zero] using cost

#print axioms round_actual
end KMeansChordObjective
