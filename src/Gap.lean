import ClockSecant
import FrozenSecant
import TangentBridge

namespace KMeansCentered
open KMeansBox KMeansClock KMeansFrozen KMeansIntegerReplay
open scoped BigOperators

/-- Atoms that need a domain-specific enclosure before evaluating the
polynomial and positive-part operations common to the four endpoints. -/
inductive Slot | u | z | W | w | y | a | P | τ | fu | fz | t | t' | inv | inv'
  deriving DecidableEq

inductive Form
  | slot : Slot → Form
  | lit : ℚ → Form
  | add : Form → Form → Form
  | sub : Form → Form → Form
  | mul : Form → Form → Form
  | pos : Form → Form

namespace Form
instance : Add Form := ⟨Form.add⟩
instance : Sub Form := ⟨Form.sub⟩
instance : Mul Form := ⟨Form.mul⟩
instance (n : ℕ) : OfNat Form n := ⟨Form.lit n⟩
def sq (p : Form) := p*p

def value (s : Slot → ℝ) : Form → ℝ
  | slot i => s i
  | lit r => r
  | add p q => value s p+value s q
  | sub p q => value s p-value s q
  | mul p q => value s p*value s q
  | pos p => max 0 (value s p)

def jet (s : Slot → Jet) : Form → Jet
  | slot i => s i
  | lit r => const (Box.point r)
  | add p q => KMeansCentered.add (jet s p) (jet s q)
  | sub p q => KMeansCentered.sub (jet s p) (jet s q)
  | mul p q => KMeansCentered.mul (jet s p) (jet s q)
  | pos p => KMeansCentered.pos (jet s p)

theorem sound (f : Form) (J : Slot → Jet) (s c : Slot → ℝ) (h : Fin 4 → ℝ)
    (ht : ∀ i, (J i).Holds h (s i) (c i)) : (jet J f).Holds h (value s f) (value c f) := by
  induction f with
  | slot i => exact ht i
  | lit r => exact const_sound (Box.point_holds r) h
  | add p q hp hq => exact add_sound hp hq
  | sub p q hp hq => exact sub_sound hp hq
  | mul p q hp hq => exact mul_sound hp hq
  | pos p hp => exact pos_sound hp

def endpointForm (e b : Bool) (U Z t D : Form) : Form :=
  let τ := slot .τ
  let W := slot .W
  let y := slot .y
  let a := slot .a
  let P := slot .P
  let α := if e then 1-τ else 1
  let k := α*(U+Z)
  let base := U+k*D
  let offset := (1-t)*(2*base*k*τ*sq D)
  let core := if b then a*sq U+2*P*y*sq W+(1-t)*offset else sq base - pos (sq Z-a*sq U)-t*offset
  core + if e then (if b then 1-y else 1)*P*(sq W+sq U) else 0

def gapForm (e e' b b' : Bool) : Form :=
  let U := slot .u
  let Z := slot .z
  let W := slot .W
  let w := slot .w
  let rhs := 2*(9+2*slot .P*sq w)*sq W+slot .fu*(sq Z-sq W)+slot .fz*(sq U-sq W)
  endpointForm e b U Z (slot .t) (slot .inv) + endpointForm e' b' Z U (slot .t') (slot .inv') - rhs
end Form

def lit (r : ℚ) : Jet := const (Box.point r)
private theorem lit_sound (r : ℚ) (h : Fin 4 → ℝ) : (lit r).Holds h r r :=
  const_sound (Box.point_holds _) h

def slots (B : Fin 4 → Box) (e e' : Bool) (t t' : ℚ) : Slot → Jet :=
  let x := var (B 0) 0
  let v := var (B 1) 1
  let U := var (B 2) 2
  let Z := var (B 3) 3
  let J := momentJet 1 x
  let I := sub (lit 1) (momentJet 0 x)
  let w := mul (sub (lit 1) x) v
  let P := mul (lit 4) J
  let τ := mul (lit (21/25)) J
  fun
  | .u => U | .z => Z | .W => sub (sub (lit 1) U) Z | .w => w | .y => add x w
  | .a => add (add (lit 1) (mul (lit 8) I)) (mul (mul (lit 2) P) w)
  | .τ => τ | .P => P
  | .fu => multiplierJet e (ratioJet U Z) | .fz => multiplierJet e' (ratioJet Z U)
  | .t => lit t | .t' => lit t' | .inv => inv (sub (lit 1) (mul τ (lit t)))
  | .inv' => inv (sub (lit 1) (mul τ (lit t')))

noncomputable def realSlots (p : Fin 4 → ℝ) (e e' : Bool) (t t' : ℚ) : Slot → ℝ :=
  let x := p 0; let v := p 1; let U := p 2; let Z := p 3
  let W := 1-U-Z; let w := (1-x)*v; let P := 4*slope x; let τ := 21/25*slope x
  fun
  | .u => U | .z => Z | .W => W | .w => w | .y => x+w | .P => P | .τ => τ
  | .a => 1+8*value x+2*P*w
  | .fu => multiplier e (U/W) | .fz => multiplier e' (Z/W)
  | .t => t | .t' => t' | .inv => 1/(1-τ*t) | .inv' => 1/(1-τ*t')

theorem slots_sound (B : Fin 4 → Box) (p c : Fin 4 → ℝ) (hp : ∀ i, (B i).holds (p i))
    (hc : ∀ i, (B i).holds (c i)) (e e' : Bool) (t t' : ℚ)
    (hl : 0 ≤ (B 0).lo) (hh : (B 0).hi ≤ 1) (ht : t ≤ 1) (ht' : t' ≤ 1)
    (hw : 0 < ((1:Box)-B 2-B 3).lo) :
    ∀ i, (slots B e e' t t' i).Holds (fun i => p i-c i)
      (realSlots p e e' t t' i) (realSlots c e e' t t' i) := by
  let h := fun i => p i-c i
  have vars (i : Fin 4) := var_sound (B i) i p c (hp i) (hc i)
  have L (r : ℚ) := lit_sound r h
  have one : (lit 1).Holds h (1:ℝ) 1 := by simpa only [Rat.cast_one] using L 1
  have two : (lit 2).Holds h (2:ℝ) 2 := by simpa only [Rat.cast_ofNat] using L 2
  have four : (lit 4).Holds h (4:ℝ) 4 := by simpa only [Rat.cast_ofNat] using L 4
  have eight : (lit 8).Holds h (8:ℝ) 8 := by simpa only [Rat.cast_ofNat] using L 8
  have κ : (lit (21/25)).Holds h (21/25:ℝ) (21/25:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using L (21/25)
  have J := moment_sound 1 (vars 0) hl hh
  rw [← (moment_clocks _).2,← (moment_clocks _).2] at J
  have I := sub_sound one (moment_sound 0 (vars 0) hl hh)
  rw [← (moment_clocks _).1,← (moment_clocks _).1] at I
  have P := mul_sound four J
  have τ := mul_sound κ J
  have w := mul_sound (sub_sound one (vars 0)) (vars 1)
  have reverse : 0 < ((1:Box)-B 3-B 2).lo := by
    change 0 < (1:ℚ)-(B 2).hi-(B 3).hi at hw
    change 0 < (1:ℚ)-(B 3).hi-(B 2).hi
    linarith
  have den (x : ℝ) (hx : (B 0).holds x) (t : ℚ) (ht : t ≤ 1) :
      1/2 ≤ 1-(21/25*slope x)*t := by
    have pos := (show (0:ℝ) ≤ (B 0).lo by exact_mod_cast hl).trans hx.1
    obtain ⟨_,_,js,jl⟩ := envelopes x pos
    have tb : (t:ℝ) ≤ 1 := by exact_mod_cast ht
    have hτ : 0 ≤ 21/25*slope x := by positivity
    linarith only [mul_le_mul_of_nonneg_left tb hτ,jl]
  intro i
  cases i with
  | u => exact vars 2
  | z => exact vars 3
  | W => exact sub_sound (sub_sound one (vars 2)) (vars 3)
  | w => exact w
  | y => exact add_sound (vars 0) w
  | a => exact add_sound (add_sound one (mul_sound eight I)) (mul_sound (mul_sound two P) w)
  | P => exact P
  | τ => exact τ
  | fu => exact frozen_sound e (ratio_sound (vars 2) (vars 3) hw)
  | fz =>
    have z := frozen_sound e' (ratio_sound (vars 3) (vars 2) reverse)
    rw [show 1-p 3-p 2 = 1-p 2-p 3 by ring, show 1-c 3-c 2 = 1-c 2-c 3 by ring] at z
    exact z
  | t => exact L t
  | t' => exact L t'
  | inv => exact inv_sound (sub_sound one (mul_sound τ (L t))) (den _ (hp 0) _ ht) (den _ (hc 0) _ ht)
  | inv' => exact inv_sound (sub_sound one (mul_sound τ (L t'))) (den _ (hp 0) _ ht') (den _ (hc 0) _ ht')

/-- The gap evaluated from the compact coordinates, using the unclamped
frozen multiplier. -/
noncomputable def physicalGap (p : Fin 4 → ℝ) (e e' b b' : Bool) (t t' : ℚ) : ℝ :=
  let S := realSlots p e e' t t'
  KMeansKernel.tangent e b (S .u) (S .z) (S .W) (S .t) (S .τ) (S .a) (S .P) (S .y) +
  KMeansKernel.tangent e' b' (S .z) (S .u) (S .W) (S .t') (S .τ) (S .a) (S .P) (S .y) -
  (2*(9+2*S .P*(S .w)^2)*(S .W)^2+S .fu*((S .z)^2-(S .W)^2)+S .fz*((S .u)^2-(S .W)^2))

private theorem value_endpoint (S : Slot → ℝ) (e b : Bool) (U Z t i : Form)
    (hi : Form.value S i = (1-S .τ*Form.value S t)⁻¹) :
    (Form.endpointForm e b U Z t i).value S = endpoint e b (U.value S) (Z.value S) (S .W)
       (t.value S) (S .τ) (S .a) (S .P) (S .y) := by
  cases e <;> cases b <;> simp only [Form.endpointForm,endpoint,KMeansKernel.factor,Form.sq,
    HMul.hMul,OfNat.ofNat,Mul.mul,HSub.hSub,Sub.sub,HAdd.hAdd,Add.add] <;>
    simp only [Form.value,hi,pow_two,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,
      Bool.false_eq_true,ite_true,ite_false,Rat.cast_natCast,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] <;> rfl

theorem actual_gap (p : Fin 4 → ℝ) (e e' b b' : Bool) (t t' : ℚ)
    (hp : 0 ≤ p 0) (ht : t ≤ 1) (ht' : t' ≤ 1) :
    (Form.gapForm e e' b b').value (realSlots p e e' t t') = physicalGap p e e' b b' t t' := by
  let S := realSlots p e e' t t'
  have nz (r : ℚ) (hr : r ≤ 1) : 1-S .τ*r ≠ 0 := by
    obtain ⟨_,_,lo,hi⟩ := envelopes (p 0) hp
    have st : 0 ≤ S .τ := by dsimp [S,realSlots]; positivity
    have sl : S .τ ≤ 1/2 := by dsimp [S,realSlots]; linarith
    have rt : (r:ℝ) ≤ 1 := by exact_mod_cast hr
    linarith only [mul_le_mul_of_nonneg_left rt st,sl]
  have first := value_endpoint S e b (.slot .u) (.slot .z) (.slot .t) (.slot .inv) (one_div _)
  have second := value_endpoint S e' b' (.slot .z) (.slot .u) (.slot .t') (.slot .inv') (one_div _)
  dsimp only [Form.value] at first second
  have n₁ : 1-S .τ*S .t ≠ 0 := nz t ht
  have n₂ : 1-S .τ*S .t' ≠ 0 := nz t' ht'
  rw [endpoint_eq_tangent e b (S .u) (S .z) (S .W) (S .t) (S .τ) (S .a) (S .P) (S .y) n₁] at first
  rw [endpoint_eq_tangent e' b' (S .z) (S .u) (S .W) (S .t') (S .τ) (S .a) (S .P) (S .y) n₂] at second
  change _+_-_ = _+_-_
  rw [first,second]
  congr 1
  change 2*(9+2*S .P*(S .w*S .w))*(S .W*S .W)+S .fu*(S .z*S .z-S .W*S .W)+
    S .fz*(S .u*S .u-S .W*S .W) = _
  simp only [pow_two]
  rfl

end KMeansCentered
