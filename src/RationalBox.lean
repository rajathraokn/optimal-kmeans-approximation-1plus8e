import ClockInterval

/-! Exact rational intervals for the compact kernel checker. -/
namespace KMeansBox

structure Box where
  lo : ℚ
  hi : ℚ
deriving Repr, DecidableEq

namespace Box
def point (q : ℚ) : Box := ⟨q,q⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def mul (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def posPart (a : Box) : Box := ⟨max 0 a.lo,max 0 a.hi⟩
/-- The kernel denominators 1-τt are at least 1/2. -/
def invHalf (a : Box) : Box := ⟨1/(max (1/2) a.hi),1/(max (1/2) a.lo)⟩
def holds (a : Box) (x : ℝ) : Prop := (a.lo:ℝ) ≤ x ∧ x ≤ (a.hi:ℝ)

theorem point_holds (q : ℚ) : (point q).holds (q:ℝ) := ⟨le_rfl,le_rfl⟩
theorem add_holds {a b : Box} {x y : ℝ} (h : a.holds x) (g : b.holds y) :
    (add a b).holds (x+y) := by
  simpa only [holds,add,Rat.cast_add] using And.intro (add_le_add h.1 g.1) (add_le_add h.2 g.2)
theorem sub_holds {a b : Box} {x y : ℝ} (h : a.holds x) (g : b.holds y) :
    (sub a b).holds (x-y) := by
  simpa only [holds,sub,Rat.cast_sub] using And.intro (sub_le_sub h.1 g.2) (sub_le_sub h.2 g.1)

private theorem affine {a b x c L H : ℝ} (l : a ≤ x) (r : x ≤ b)
    (u : L ≤ a*c ∧ a*c ≤ H) (v : L ≤ b*c ∧ b*c ≤ H) : L ≤ x*c ∧ x*c ≤ H := by
  rcases le_total 0 c with pos | neg
  · exact ⟨u.1.trans (mul_le_mul_of_nonneg_right l pos), (mul_le_mul_of_nonneg_right r pos).trans v.2⟩
  · exact ⟨v.1.trans (mul_le_mul_of_nonpos_right r neg), (mul_le_mul_of_nonpos_right l neg).trans u.2⟩

theorem mul_holds {a b : Box} {x y : ℝ} (h : a.holds x) (g : b.holds y) :
    (mul a b).holds (x*y) := by
  unfold holds mul
  push_cast
  apply affine h.1 h.2
  all_goals
    rw [mul_comm _ y]
    apply affine g.1 g.2
    all_goals constructor <;> simp only [min_le_iff,le_max_iff] <;> (first | exact Or.inl (Or.inl (le_of_eq (mul_comm _ _))) | exact Or.inl (Or.inr (le_of_eq (mul_comm _ _))) | exact Or.inr (Or.inl (le_of_eq (mul_comm _ _))) | exact Or.inr (Or.inr (le_of_eq (mul_comm _ _))))

theorem posPart_holds {a : Box} {x : ℝ} (h : a.holds x) :
    a.posPart.holds (max 0 x) := by
  unfold holds posPart
  push_cast
  exact ⟨max_le_max_left 0 h.1,max_le_max_left 0 h.2⟩

theorem invHalf_holds {a : Box} {x : ℝ} (h : a.holds x) (hx : 1/2 ≤ x) :
    a.invHalf.holds (1/x) := by
  unfold holds invHalf
  push_cast
  have pos : 0 < x := by linarith
  exact ⟨one_div_le_one_div_of_le pos (h.2.trans (le_max_right _ _)),
    one_div_le_one_div_of_le ((by norm_num : (0:ℝ) < 1/2).trans_le (le_max_left _ _)) (max_le hx h.1)⟩

def roundOut (a : Box) : Box :=
  ⟨(⌊a.lo*2^80⌋ : ℚ)/2^80, (⌈a.hi*2^80⌉ : ℚ)/2^80⟩

theorem roundOut_holds {a : Box} {x : ℝ} (h : a.holds x) : a.roundOut.holds x := by
  have pos : (0:ℚ) < 2^80 := by positivity
  have l := (div_le_iff₀ pos).mpr (Int.floor_le (a.lo*2^80))
  have r := (le_div_iff₀ pos).mpr (Int.le_ceil (a.hi*2^80))
  have lo : a.roundOut.lo ≤ a.lo := l
  have hi : a.hi ≤ a.roundOut.hi := r
  exact ⟨(Rat.cast_le.mpr lo).trans h.1,h.2.trans (Rat.cast_le.mpr hi)⟩

def momentBox (k : ℕ) (a : Box) : Box :=
  roundOut ⟨KMeansClock.momentPoly k a.hi-KMeansClock.clockError,
   KMeansClock.momentPoly k a.lo+KMeansClock.clockError⟩

theorem moment_holds (k : ℕ) {a : Box} {x : ℝ} (h : a.holds x)
    (hl : 0 ≤ a.lo) (hh : a.hi ≤ 1) : (momentBox k a).holds (KMeansClock.moment k x) :=
  roundOut_holds (KMeansClock.moment_interval k a.lo a.hi x hl hh h.1 h.2)

end Box
end KMeansBox
