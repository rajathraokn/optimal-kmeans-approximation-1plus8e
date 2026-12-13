import Leaf

namespace KMeansCentered
open KMeansBox KMeansFrozen KMeansClock
open private KMeansBox.ratio_holds KMeansBox.capped_multiplier from KernelBoxInput

/-- Natural enclosure used also on boxes meeting the face U+Z=1. -/
def naturalSlots (B : Fin 4 → Box) (e e' : Bool) (t t' : ℚ) : Slot → Box :=
  let x := B 0
  let U := B 2
  let Z := B 3
  let W := (1-U-Z : Box).posPart
  let w := (1-x)*B 1
  let J := Box.momentBox 1 x
  let I := 1-Box.momentBox 0 x
  let P := 4*J
  let τ := Box.point (21/25)*J
  fun
  | .u => U | .z => Z | .W => W | .w => w | .y => x+w
  | .a => 1+8*I+2*P*w | .τ => τ | .P => P
  | .fu => multiplierBox e (ratioBox U W) | .fz => multiplierBox e' (ratioBox Z W)
  | .t => Box.point t | .t' => Box.point t'
  | .inv => ((1:Box)-τ*Box.point t).invHalf | .inv' => ((1:Box)-τ*Box.point t').invHalf

def Form.range (S : Slot → Box) : Form → Box
  | .slot i => S i
  | .lit r => Box.point r
  | .add f g => f.range S+g.range S
  | .sub f g => f.range S-g.range S
  | .mul f g => f.range S*g.range S
  | .pos f => (f.range S).posPart

theorem Form.range_sound (f : Form) (J : Slot → Box) (s : Slot → ℝ)
    (h : ∀ i, (J i).holds (s i)) : (f.range J).holds (f.value s) := by
  induction f with
  | slot i => exact h i
  | lit r => exact Box.point_holds _
  | add p q l r => exact Box.add_holds l r
  | sub p q l r => exact Box.sub_holds l r
  | mul p q l r => exact Box.mul_holds l r
  | pos p l => exact Box.posPart_holds l

theorem naturalSlots_sound (B : Fin 4 → Box) (p : Fin 4 → ℝ) (hp : ∀ i, (B i).holds (p i))
    (e e' : Bool) (t t' : ℚ) (hl : 0 ≤ (B 0).lo) (hh : (B 0).hi ≤ 1) (ht : t ≤ 1) (ht' : t' ≤ 1)
    (hu : 0 ≤ p 2) (hz : 0 ≤ p 3) (hw : p 2+p 3 < 1) :
    ∀ i, (naturalSlots B e e' t t' i).holds (realSlots p e e' t t' i) := by
  let L := fun (q : ℚ) => Box.point_holds q
  have one : (1:Box).holds (1:ℝ) := by have h := L 1; simp only [Rat.cast_one] at h ⊢; exact h
  have two : (2:Box).holds (2:ℝ) := by have h := L 2; simp only [Rat.cast_ofNat] at h ⊢; exact h
  have four : (4:Box).holds (4:ℝ) := by have h := L 4; simp only [Rat.cast_ofNat] at h ⊢; exact h
  have eight : (8:Box).holds (8:ℝ) := by have h := L 8; simp only [Rat.cast_ofNat] at h ⊢; exact h
  have κ : (Box.point (21/25)).holds (21/25:ℝ) := by have h := L (21/25); simp only [Rat.cast_div,Rat.cast_ofNat] at h ⊢; exact h
  have I := Box.sub_holds one (Box.moment_holds 0 (hp 0) hl hh)
  have J := Box.moment_holds 1 (hp 0) hl hh
  rw [← (moment_clocks _).1] at I
  rw [← (moment_clocks _).2] at J
  have P := Box.mul_holds four J
  have τ := Box.mul_holds κ J
  have w := Box.mul_holds (Box.sub_holds one (hp 0)) (hp 1)
  have wp : 0 < 1-p 2-p 3 := by linarith
  have W := Box.posPart_holds (Box.sub_holds (Box.sub_holds one (hp 2)) (hp 3))
  rw [max_eq_right wp.le] at W
  have den (r : ℚ) (hr : r ≤ 1) : 1/2 ≤ 1-(21/25*slope (p 0))*(r:ℝ) := by
    have xpos := (show (0:ℝ) ≤ (B 0).lo by exact_mod_cast hl).trans (hp 0).1
    obtain ⟨_,_,js,jl⟩ := envelopes _ xpos
    have rt : (r:ℝ) ≤ 1 := by exact_mod_cast hr
    have st : 0 ≤ 21/25*slope (p 0) := by positivity
    linarith only [mul_le_mul_of_nonneg_left rt st,jl]
  intro i
  cases i with
  | u => exact hp 2
  | z => exact hp 3
  | W => exact W
  | w => exact w
  | y => exact Box.add_holds (hp 0) w
  | a => exact Box.add_holds (Box.add_holds one (Box.mul_holds eight I)) (Box.mul_holds (Box.mul_holds two P) w)
  | P => exact P
  | τ => exact τ
  | fu => have h := multiplierBox_holds e _ (KMeansBox.ratio_holds _ _ (hp 2) W hu wp); simp only [KMeansBox.capped_multiplier] at h ⊢; exact h
  | fz => have h := multiplierBox_holds e' _ (KMeansBox.ratio_holds _ _ (hp 3) W hz wp); simp only [KMeansBox.capped_multiplier] at h ⊢; exact h
  | t => exact L t
  | t' => exact L t'
  | inv => exact Box.invHalf_holds (Box.sub_holds one (Box.mul_holds τ (L t))) (den _ ht)
  | inv' => exact Box.invHalf_holds (Box.sub_holds one (Box.mul_holds τ (L t'))) (den _ ht')

def naturalCheck (B : Fin 4 → Box) (e e' : Bool) (t t' : ℚ) : Bool :=
  decide (0 ≤ (B 0).lo ∧ (B 0).hi ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1) &&
  decide (∀ b b' : Bool, ((Form.gapForm e e' b b').range (naturalSlots B e e' t t')).hi ≤ 0)

theorem naturalCheck_sound (B : Fin 4 → Box) (e e' : Bool) (t t' : ℚ)
    (ok : naturalCheck B e e' t t' = true) (p : Fin 4 → ℝ) (hp : ∀ i, (B i).holds (p i))
    (hu : 0 ≤ p 2) (hz : 0 ≤ p 3) (hw : p 2+p 3 < 1) :
    0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ ∀ b b', physicalGap p e e' b b' t t' ≤ 0 := by
  simp only [naturalCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hl,hh,lo,hi,lo',hi'⟩,test⟩ := ok
  refine ⟨lo,hi,lo',hi',?_⟩
  intro b b'
  have xpos := (show (0:ℝ) ≤ (B 0).lo by exact_mod_cast hl).trans (hp 0).1
  rw [← actual_gap p e e' b b' t t' xpos hi hi']
  apply (Form.range_sound _ _ _ (naturalSlots_sound B p hp e e' t t' hl hh hi hi' hu hz hw)).2.trans
  exact_mod_cast test b b'

#print axioms naturalCheck_sound
end KMeansCentered
