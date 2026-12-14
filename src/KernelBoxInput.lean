import KernelBox

/-! Enclose the frozen multiplier directly from compact coordinates, even
when a box touches the unused face W=0. Only positive-W points are needed. -/
namespace KMeansBox
open KMeansKernel KMeansClock KMeansFrozen

def ratioBox (a w : Box) : Box :=
  ⟨if 0 < w.hi then min 10 (max 0 a.lo/w.hi) else 0,
   if 0 < w.lo then min 10 (max 0 a.hi/w.lo) else 10⟩

private theorem ratio_holds (a w : Box) {A W : ℝ} (ha : a.holds A) (hw : w.holds W)
    (nz : 0 ≤ A) (pos : 0 < W) : (ratioBox a w).holds (min 10 (A/W)) := by
  have wh : (0:ℚ) < w.hi := Rat.cast_pos.mp (pos.trans_le hw.2)
  have lower : (max 0 (a.lo:ℝ))/(w.hi:ℝ) ≤ A/W :=
    div_le_div₀ nz (max_le nz ha.1) pos hw.2
  unfold ratioBox Box.holds
  rw [ite_eq_left wh]
  constructor
  · push_cast
    exact min_le_min_left 10 lower
  · by_cases wl : 0 < w.lo
    · rw [ite_eq_left wl]
      push_cast
      exact min_le_min_left 10 (div_le_div₀ (le_max_left _ _)
        (ha.2.trans (le_max_right _ _)) (Rat.cast_pos.mpr wl) hw.1)
    · rw [ite_eq_right wl]; push_cast; exact min_le_left _ _

private theorem capped_multiplier (e : Bool) (x : ℝ) :
    multiplier e (min 10 x) = multiplier e x := by
  rcases le_total x 10 with hx | hx
  · rw [min_eq_right hx]
  · rw [min_eq_left hx,on_tail e x hx,on_tail e 10 le_rfl]

end KMeansBox
