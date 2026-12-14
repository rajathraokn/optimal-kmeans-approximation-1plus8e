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
/-- The kernel denominators 1-τt are at least 1/2. -/
def invHalf (a : Box) : Box := ⟨1/(max (1/2) a.hi),1/(max (1/2) a.lo)⟩
def holds (a : Box) (x : ℝ) : Prop := (a.lo:ℝ) ≤ x ∧ x ≤ (a.hi:ℝ)

theorem point_holds (q : ℚ) : (point q).holds (q:ℝ) := ⟨le_rfl,le_rfl⟩
def roundOut (a : Box) : Box :=
  ⟨(⌊a.lo*2^80⌋ : ℚ)/2^80, (⌈a.hi*2^80⌉ : ℚ)/2^80⟩

def momentBox (k : ℕ) (a : Box) : Box :=
  roundOut ⟨KMeansClock.momentPoly k a.hi-KMeansClock.clockError,
   KMeansClock.momentPoly k a.lo+KMeansClock.clockError⟩

end Box
end KMeansBox
