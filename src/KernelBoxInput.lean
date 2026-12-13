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

structure DomainBox where
  x : Box
  v : Box
  u : Box
  z : Box

def makeInputs (B : DomainBox) (e e' : Bool) : Inputs :=
  let W := 1-B.u-B.z
  ⟨B.x,B.v,B.u,B.z,multiplierBox e (ratioBox B.u W),multiplierBox e' (ratioBox B.z W)⟩

/-- Acceptance alone supplies both frozen multiplier enclosures and the
clock error bounds. No separate real-valued box certificate is an input. -/
theorem physical_box (B : DomainBox) (t t' : ℚ) (e e' : Bool) (x v U Z : ℝ)
    (hl : 0 ≤ B.x.lo) (hH : B.x.hi ≤ 1) (hx : B.x.holds x) (hv : B.v.holds v)
    (hu : B.u.holds U) (hz : B.z.holds Z) (u0 : 0 ≤ U) (z0 : 0 ≤ Z) (finite : U+Z<1)
    (hT : t ≤ 1) (hT' : t' ≤ 1) (ok : accepts (makeInputs B e e') t t' e e' = true) :
    let W := 1-U-Z
    let w := (1-x)*v
    let y := x+w
    let τ := 21/25*slope x
    let P := 4*slope x
    let a := 1+8*value x+2*P*w
    ∀ b b', tangent e b U Z W t τ a P y+tangent e' b' Z U W t' τ a P y ≤
       2*(9+2*P*w^2)*W^2+multiplier e (U/W)*(Z^2-W^2)+multiplier e' (Z/W)*(U^2-W^2) := by
  have one : (1:Box).holds (1:ℝ) := by have h := Box.point_holds (1:ℚ); simp only [Rat.cast_one] at h; exact h
  have hw := Box.sub_holds (Box.sub_holds one hu) hz
  have wp : 0 < 1-U-Z := by linarith
  have l := multiplierBox_holds e _ (ratio_holds _ _ hu hw u0 wp)
  have r := multiplierBox_holds e' _ (ratio_holds _ _ hz hw z0 wp)
  rw [capped_multiplier] at l r
  exact accepts_sound (makeInputs B e e') t t' e e' x v U Z hl hH hx hv hu hz l r hT hT' ok

#print axioms physical_box
end KMeansBox
