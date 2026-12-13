import Mathlib.Tactic

/-! The cyclic settlement of the single fractional star in GP.16. There
are two possible lengths, d cyclic shifts, and two nominal outcomes. -/
namespace KMeansSpecialStar
open scoped BigOperators
variable {d : ℕ} [NeZero d]

def interval (d h : ℕ) : Finset (Fin d) :=
  Finset.univ.map (Fin.castLEEmb (min_le_right h d))

def window (d h : ℕ) [NeZero d] (r : Fin d) : Finset (Fin d) :=
  (interval d h).map (Equiv.addRight r).toEmbedding

theorem window_card (h : ℕ) (r : Fin d) (le : h ≤ d) : (window d h r).card=h := by
  simp [window,interval,min_eq_left le]

theorem hit_count (h : ℕ) (t : Fin d) (le : h ≤ d) :
    (Finset.univ.filter fun r => t ∈ window d h r).card = h := by
  have eq : (Finset.univ.filter fun r => t ∈ window d h r) =
      (interval d h).map (Equiv.subLeft t).toEmbedding := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,window,Finset.mem_map,
      Equiv.toEmbedding_apply,Equiv.coe_addRight,Equiv.subLeft_apply]
    constructor
    · rintro ⟨x,mem,eq⟩
      exact ⟨x,mem,by rw [← eq]; abel⟩
    · rintro ⟨x,mem,eq⟩
      exact ⟨x,mem,by rw [← eq]; abel⟩
  rw [eq]
  simp [interval,min_eq_left le]

def mix (p a b : ℚ) := (1-p)*a+p*b
def uniform (v : Fin d → ℚ) := (∑ r, v r)/(d:ℚ)

theorem uniform_one (c : ℚ) : uniform (d:=d) (fun _ => c) = c := by
  simp [uniform,NeZero.ne d]

theorem uniform_hit (h : ℕ) (t : Fin d) (le : h ≤ d) :
    uniform (fun r => if t ∈ window d h r then 1 else 0) = (h:ℚ)/d := by
  unfold uniform
  congr 1
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,hit_count h t le]

def floorCount (ξ : ℚ) (d : ℕ) := ⌊(d:ℚ)*ξ⌋₊
def extra (ξ : ℚ) (d : ℕ) := (d:ℚ)*ξ-(floorCount ξ d : ℕ)
def length (ξ : ℚ) (d : ℕ) (up : Bool) := floorCount ξ d + if up then 1 else 0

def average (ξ : ℚ) (v : Bool → Fin d → Bool → ℚ) :=
  mix (extra ξ d)
    (uniform fun r => mix ξ (v false r false) (v false r true))
    (uniform fun r => mix ξ (v true r false) (v true r true))

def demand (ξ : ℚ) (t : Fin d) (up : Bool) (r : Fin d) (_ : Bool) : ℚ :=
  if t ∈ window d (length ξ d up) r then 1 else 0

def nominal (_ : Bool) (_ : Fin d) (b : Bool) : ℚ := if b then 1 else 0

theorem count_range (ξ : ℚ) (lo : 0 ≤ ξ) (hi : ξ < 1) :
    0 ≤ extra ξ d ∧ extra ξ d < 1 ∧ floorCount ξ d+1 ≤ d := by
  have pos : (0:ℚ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have f := Nat.floor_le (mul_nonneg pos.le lo)
  have u := Nat.lt_floor_add_one ((d:ℚ)*ξ)
  have len : (⌊(d:ℚ)*ξ⌋₊ : ℚ)<d := f.trans_lt (by nlinarith only [mul_lt_mul_of_pos_left hi pos])
  refine ⟨sub_nonneg.mpr f,?_,?_⟩
  · dsimp [extra,floorCount]; linarith
  · exact_mod_cast (show ⌊(d:ℚ)*ξ⌋₊ < d by exact_mod_cast len)

theorem average_nominal (ξ : ℚ) : average (d:=d) ξ nominal=ξ := by
  simp only [average,nominal,Bool.false_eq_true,if_false,if_true,mix,mul_zero,zero_add,mul_one,uniform_one]
  ring

theorem average_demand (ξ : ℚ) (t : Fin d) (lo : 0 ≤ ξ) (hi : ξ<1) :
    average ξ (demand ξ t)=ξ := by
  have lim := (count_range (d:=d) ξ lo hi).2.2
  have m (a : ℚ) : mix ξ a a=a := by unfold mix; ring
  simp only [average,demand,m,length,Bool.false_eq_true,if_false,if_true,add_zero,
    uniform_hit _ _ (by omega : floorCount ξ d ≤ d),uniform_hit _ _ lim]
  unfold mix extra
  push_cast
  field_simp [show (d : ℚ) ≠ 0 by exact_mod_cast NeZero.ne d]
  ring

theorem average_affine (ξ a b : ℚ) (v : Bool → Fin d → Bool → ℚ) :
    average ξ (fun h r k => a+b*v h r k)=a+b*average ξ v := by
  have m (t l r : ℚ) : mix t (a+b*l) (a+b*r)=a+b*mix t l r := by unfold mix; ring
  have u (f : Fin d → ℚ) : uniform (fun r => a+b*f r)=a+b*uniform f := by
    unfold uniform
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [show (d : ℚ) ≠ 0 by exact_mod_cast NeZero.ne d]
  simp only [average,m,u]

omit [NeZero d] in
theorem average_add (ξ : ℚ) (f g : Bool → Fin d → Bool → ℚ) :
    average ξ (fun h r k => f h r k+g h r k)=average ξ f+average ξ g := by
  have m (p a b c e : ℚ) : mix p (a+c) (b+e)=mix p a b+mix p c e := by unfold mix; ring
  have u (v w : Fin d → ℚ) : uniform (fun r => v r+w r)=uniform v+uniform w := by
    unfold uniform; rw [Finset.sum_add_distrib,add_div]
  simp only [average,m,u]

inductive Choice (d : ℕ) where
  | nominal
  | target (t : Fin d)

def indicator (ξ : ℚ) : Choice d → Bool → Fin d → Bool → ℚ
  | .nominal => nominal
  | .target t => demand ξ t

theorem indicator_mean (ξ : ℚ) (lo : 0 ≤ ξ) (hi : ξ < 1) (c : Choice d) :
    average ξ (indicator ξ c)=ξ := by
  cases c with
  | nominal => exact average_nominal ξ
  | target t => exact average_demand ξ t lo hi

theorem indicator_binary (ξ : ℚ) (c : Choice d) (h : Bool) (r : Fin d) (k : Bool) :
    indicator ξ c h r k=0 ∨ indicator ξ c h r k=1 := by
  cases c with
  | nominal => cases k <;> simp [indicator,nominal]
  | target t => dsimp [indicator,demand]; split <;> simp

/-- After freezing the other coordinates, every relevant Stage A linear
or quadratic term involves one activation or the nominal variable. Its
mean is exactly its chord, independently of joint target correlations. -/
theorem square_mean (ξ a b : ℚ) (lo : 0 ≤ ξ) (hi : ξ < 1) (c : Choice d) :
    average ξ (fun h r k => (a+b*indicator ξ c h r k)^2) =
      (a+b*ξ)^2+b^2*ξ*(1-ξ) := by
  have eq (h : Bool) (r : Fin d) (k : Bool) :
      (a+b*indicator ξ c h r k)^2 = a^2+((a+b)^2-a^2)*indicator ξ c h r k := by
    rcases indicator_binary ξ c h r k with e|e <;> rw [e] <;> ring
  simp only [eq,average_affine,indicator_mean ξ lo hi]
  ring

/-- The selected Bernoulli outcome has positive weight, including when
the interpolation parameter is an endpoint. -/
def chooseBit (p a b : ℚ) : Bool :=
  if p≤0 then false else if 1≤p then true else decide (b<a)

theorem choose_spec (p a b : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    (if chooseBit p a b then b else a) ≤ mix p a b ∧
      (if chooseBit p a b then 0<p else p<1) := by
  by_cases z : p≤0
  · have eq := le_antisymm z lo
    simp [eq,chooseBit,mix]
  by_cases o : 1≤p
  · have eq := le_antisymm hi o
    simp [eq,chooseBit,mix]
  by_cases small : b<a
  · simp only [chooseBit,if_neg z,if_neg o,decide_eq_true small,if_true,mix]
    exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr small.le)],lt_of_not_ge z⟩
  · simp only [chooseBit,if_neg z,if_neg o,decide_eq_false small,Bool.false_eq_true,if_false,mix]
    exact ⟨by nlinarith only [mul_nonneg lo (sub_nonneg.mpr (le_of_not_gt small))],lt_of_not_ge o⟩

def bestShift (v : Fin d → ℚ) : Fin d :=
  let prices := Finset.univ.image v
  let best := prices.min' (Finset.univ_nonempty.image v)
  let tied := Finset.univ.filter (fun i => v i=best)
  have ex : tied.Nonempty := by
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (Finset.min'_mem prices (Finset.univ_nonempty.image v))
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩⟩
  tied.min' ex

theorem shift_min (v : Fin d → ℚ) : v (bestShift v) ≤ uniform v := by
  let best := (Finset.univ.image v).min' (Finset.univ_nonempty.image v)
  have eq : v (bestShift v)=best := by
    unfold bestShift
    exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun r => v r=best)) _)).2
  have bound (i : Fin d) : best≤v i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rw [eq,← uniform_one (d:=d) best]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => bound i)) (Nat.cast_nonneg _)

def rowValue (ξ : ℚ) (v : Bool → Fin d → Bool → ℚ) (h : Bool) (r : Fin d) :=
  mix ξ (v h r false) (v h r true)

def settle (ξ : ℚ) (v : Bool → Fin d → Bool → ℚ) : Bool × Fin d × Bool :=
  let val := rowValue ξ v
  let len := chooseBit (extra ξ d) (uniform (val false)) (uniform (val true))
  let shift := bestShift (val len)
  (len,shift,chooseBit ξ (v len shift false) (v len shift true))

/-- GP.16--GP.17: a concrete member of the 4d candidates attains at
most the mean and rounds the number of activated targets to its floor or
ceiling. The chosen activation-count discrepancy has magnitude < 1. -/
theorem settle_spec (ξ : ℚ) (lo : 0<ξ) (hi : ξ<1) (v : Bool → Fin d → Bool → ℚ) :
    let z := settle ξ v
    let W := window d (length ξ d z.1) z.2.1
    v z.1 z.2.1 z.2.2 ≤ average ξ v ∧
      (W.card=⌊(d:ℚ)*ξ⌋₊ ∨ W.card=⌈(d:ℚ)*ξ⌉₊) ∧ |(d:ℚ)*ξ-W.card|<1 := by
  let f := rowValue ξ v
  let h := chooseBit (extra ξ d) (uniform (f false)) (uniform (f true))
  let r := bestShift (f h)
  let b := chooseBit ξ (v h r false) (v h r true)
  have ⟨pos,upper,room⟩ := count_range (d:=d) ξ lo.le hi
  have ⟨len,active⟩ := choose_spec (extra ξ d) (uniform (f false)) (uniform (f true)) pos upper.le
  change (if h then uniform (f true) else uniform (f false)) ≤ average ξ v at len
  change (if h then 0<extra ξ d else extra ξ d<1) at active
  have middle := shift_min (f h)
  have button := (choose_spec ξ (v h r false) (v h r true) lo.le hi.le).1
  change (if b then v h r true else v h r false) ≤ f h r at button
  have paid : v h r b ≤ average ξ v := by
    have e : (if b then v h r true else v h r false)=v h r b := by cases b <;> rfl
    have el : (if h then uniform (f true) else uniform (f false))=uniform (f h) := by cases h <;> rfl
    exact (e ▸ button).trans (middle.trans (el ▸ len))
  refine ⟨paid,?_⟩
  change ((window d (length ξ d h) r).card=⌊(d:ℚ)*ξ⌋₊ ∨ (window d (length ξ d h) r).card=⌈(d:ℚ)*ξ⌉₊) ∧
      |(d:ℚ)*ξ-((window d (length ξ d h) r).card : ℕ)|<1
  have fit : length ξ d h ≤ d := by cases h <;> simp [length] <;> omega
  rw [window_card _ _ fit]
  change ((length ξ d h = ⌊(d:ℚ)*ξ⌋₊ ∨ length ξ d h = ⌈(d:ℚ)*ξ⌉₊) ∧
    |(d:ℚ)*ξ-(length ξ d h : ℕ)|<1)
  cases z : h with
  | false =>
    simp only [length,z,Bool.false_eq_true,if_false,add_zero]
    exact ⟨Or.inl rfl,(abs_of_nonneg pos) ▸ upper⟩
  | true =>
    have positive : 0<extra ξ d := by simpa [z] using active
    have floorLt : (floorCount ξ d : ℚ)<(d:ℚ)*ξ := sub_pos.mp positive
    have ceilEq : floorCount ξ d+1 = ⌈(d:ℚ)*ξ⌉₊ := by
      apply le_antisymm
      · have lt := floorLt.trans_le (Nat.le_ceil ((d:ℚ)*ξ))
        exact_mod_cast (show floorCount ξ d < ⌈(d:ℚ)*ξ⌉₊ by exact_mod_cast lt)
      · exact Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one ((d:ℚ)*ξ)).le)
    simp only [length,z,if_true,Nat.cast_add,Nat.cast_one]
    refine ⟨Or.inr ceilEq,?_⟩
    rw [abs_lt]
    dsimp [extra] at upper positive
    constructor <;> linarith

/-- A frozen Stage A objective is a sum of univariate quadratics, one
nominal indicator or one target activation per term. The same choice may
appear in many different terms. -/
structure CostTerm (d : ℕ) where
  choice : Choice d
  constant : ℚ
  linear : ℚ
  quadratic : ℚ

def atom (ξ : ℚ) (t : CostTerm d) (h : Bool) (r : Fin d) (b : Bool) :=
  let v := indicator ξ t.choice h r b
  t.constant+t.linear*v+t.quadratic*v^2

def frozen (ξ : ℚ) (constant : ℚ) (ts : List (CostTerm d)) (h : Bool) (r : Fin d) (b : Bool) :=
  constant+(ts.map (fun t => atom ξ t h r b)).sum

def chord (ξ : ℚ) (constant : ℚ) (ts : List (CostTerm d)) :=
  constant+(ts.map (fun t => t.constant+t.linear*ξ+t.quadratic*ξ)).sum

theorem frozen_mean (ξ constant : ℚ) (lo : 0 ≤ ξ) (hi : ξ < 1) (ts : List (CostTerm d)) :
    average ξ (frozen ξ constant ts) = chord ξ constant ts := by
  have oneTerm (t : CostTerm d) : average ξ (atom ξ t) =
      t.constant+t.linear*ξ+t.quadratic*ξ := by
    have eq (h : Bool) (r : Fin d) (b : Bool) :
        atom ξ t h r b=t.constant+(t.linear+t.quadratic)*indicator ξ t.choice h r b := by
      unfold atom
      rcases indicator_binary ξ t.choice h r b with z|z <;> rw [z] <;> ring
    have ext : atom ξ t = fun h r b => t.constant+(t.linear+t.quadratic)*indicator ξ t.choice h r b :=
      funext fun h => funext fun r => funext (eq h r)
    rw [ext,average_affine,indicator_mean ξ lo hi]
    ring
  induction ts with
  | nil =>
    have e : frozen ξ constant ([] : List (CostTerm d)) = fun _ _ _ => constant+0*nominal (d:=d) false 0 false := by
      funext h r b; simp [frozen]
    rw [e]
    simp [average,mix,uniform_one,chord]
    ring
  | cons t ts ih =>
    have eq : frozen ξ constant (t::ts) = fun h r b => atom ξ t h r b + frozen ξ constant ts h r b := by
      funext h r b
      simp only [frozen,List.map_cons,List.sum_cons]; ring
    rw [eq,average_add,ih,oneTerm]
    simp only [chord,List.map_cons,List.sum_cons]; ring

/-- The selected integral realization of the star pays at most the true
chord of the whole frozen Stage A objective, and adds strictly less than
two counts beyond the planned signed mass. -/
theorem settlement (ξ constant flag : ℚ) (lo : 0<ξ) (hi : ξ<1) (hf : flag ≤ 1) (ts : List (CostTerm d)) :
    let z := settle ξ (frozen ξ constant ts)
    let W := window d (length ξ d z.1) z.2.1
    frozen ξ constant ts z.1 z.2.1 z.2.2 ≤ chord ξ constant ts ∧
      (W.card=⌊(d:ℚ)*ξ⌋₊ ∨ W.card=⌈(d:ℚ)*ξ⌉₊) ∧
      flag*(1-ξ)+(d:ℚ)*ξ-W.card < 2 := by
  obtain ⟨cost,size,raw⟩ := settle_spec ξ lo hi (frozen ξ constant ts)
  rw [frozen_mean ξ constant lo.le hi ts] at cost
  refine ⟨cost,size,?_⟩
  have lt := (abs_lt.mp raw).2
  have bit := mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hi.le)
  linarith

#print axioms settlement
#print axioms square_mean
#print axioms settle_spec
end KMeansSpecialStar
