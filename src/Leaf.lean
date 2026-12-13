import Gap

namespace KMeansCentered
open KMeansBox
open scoped BigOperators

def midpoint (s : Box) : ℚ := (s.lo+s.hi)/2
def radius (s : Box) : ℚ := (s.hi-s.lo)/2
def midbox (B : Fin 4 → Box) : Fin 4 → Box := fun i => Box.point (midpoint (B i))

def admissible (B : Fin 4 → Box) : Bool :=
  decide (0 ≤ (B 0).lo ∧ (B 0).hi ≤ 1 ∧ 0 < ((1:Box)-B 2-B 3).lo)

def bound (B : Fin 4 → Box) (e e' b b' : Bool) (t t' : ℚ) : ℚ :=
  let f := Form.gapForm e e' b b'
  let j := f.jet (slots B e e' t t')
  let center := f.jet (slots (midbox B) e e' t t')
  min j.val.hi (center.val.hi + ∑ i, mag (j.d i)*radius (B i))

theorem bound_sound (B : Fin 4 → Box) (p : Fin 4 → ℝ) (hp : ∀ i, (B i).holds (p i))
    (ok : admissible B = true) (ok' : admissible (midbox B) = true)
    (e e' b b' : Bool) (t t' : ℚ) (ht : t ≤ 1) (ht' : t' ≤ 1) :
    physicalGap p e e' b b' t t' ≤ (bound B e e' b b' t t' : ℝ) := by
  obtain ⟨hl,hh,hw⟩ := of_decide_eq_true ok
  obtain ⟨hl',hh',hw'⟩ := of_decide_eq_true ok'
  let c := fun i => (midpoint (B i):ℝ)
  let f := Form.gapForm e e' b b'
  have hc : ∀ i, (B i).holds (c i) := by
    intro i
    obtain ⟨lo,hi⟩ := hp i
    dsimp [c,Box.holds,midpoint]
    push_cast
    constructor <;> linarith
  have hc' : ∀ i, (midbox B i).holds (c i) := fun i => Box.point_holds _
  have j := Form.sound f _ _ _ _ (slots_sound B p c hp hc e e' t t' hl hh ht ht' hw)
  have z := Form.sound f _ _ _ _ (slots_sound (midbox B) c c hc' hc' e e' t t'
    hl' hh' ht ht' hw')
  have rad : ∀ i, |p i-c i| ≤ (radius (B i):ℝ) := by
    intro i
    obtain ⟨lo,hi⟩ := hp i
    dsimp [radius,c,midpoint]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have upper := centered_upper j _ z.1.2 _ rad
  have xpos : 0 ≤ p 0 := (show (0:ℝ) ≤ (B 0).lo by exact_mod_cast hl).trans (hp 0).1
  rw [← actual_gap p e e' b b' t t' xpos ht ht']
  unfold bound
  rw [Rat.cast_min]
  exact le_min j.1.2 upper

def check (B : Fin 4 → Box) (e e' : Bool) (t t' : ℚ) : Bool :=
  admissible B && admissible (midbox B) && decide (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1) &&
    decide (∀ b b' : Bool, bound B e e' b b' t t' ≤ 0)

theorem check_sound (B : Fin 4 → Box) (e e' : Bool) (t t' : ℚ)
    (h : check B e e' t t' = true) (p : Fin 4 → ℝ) (hp : ∀ i, (B i).holds (p i)) :
    0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ ∀ b b', physicalGap p e e' b b' t t' ≤ 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,a'⟩,lo,hi,lo',hi'⟩,good⟩ := h
  refine ⟨lo,hi,lo',hi',fun b b' => (bound_sound B p hp a a' e e' b b' t t' hi hi').trans ?_⟩
  exact_mod_cast good b b'

#print axioms check_sound
end KMeansCentered
