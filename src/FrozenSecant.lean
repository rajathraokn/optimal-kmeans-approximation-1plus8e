import KnotSecant

namespace KMeansCentered
open KMeansBox KMeansFrozen

open private KMeansFrozen.q0 KMeansFrozen.rows KMeansFrozen.table_agrees from FrozenMultiplier

def frozenSlope (e : Bool) (B : Box) : Box := tableSlope e B KMeansFrozen.q0 KMeansFrozen.rows

private theorem frozenSorted : sorted KMeansFrozen.q0 KMeansFrozen.rows := by
  dsimp [sorted,KMeansFrozen.rows]
  decide +kernel

/-- The slopes of the segments actually intersected by the radius box bound
the secant of the original frozen multiplier, including crossings of knots. -/
theorem frozen_secant (e : Bool) (B : Box) {u v : ℝ} (hu : B.holds u) (hv : B.holds v) :
    ∃ k : ℝ, (frozenSlope e B).holds k ∧ multiplier e u-multiplier e v=k*(u-v) := by
  simpa only [frozenSlope,KMeansFrozen.table_agrees] using table_secant e B KMeansFrozen.q0 KMeansFrozen.rows frozenSorted u v hu hv

def multiplierJet (e : Bool) (A : Jet) : Jet :=
  ⟨multiplierBox e A.val,fun i => frozenSlope e A.val * A.d i⟩

theorem frozen_sound {A : Jet} {h : Fin 4 → ℝ} {a c : ℝ} (e : Bool) (ha : A.Holds h a c) :
    (multiplierJet e A).Holds h (multiplier e a) (multiplier e c) := by
  obtain ⟨k,hk,eq⟩ := frozen_secant e A.val ha.1 ha.2.1
  exact compose_sound (F:=multiplier e) ha (multiplierBox_holds e _ ha.1)
    (multiplierBox_holds e _ ha.2.1) hk eq

def invPos (b : Box) : Box := ⟨1/b.hi,1/b.lo⟩

private theorem invPos_holds {b : Box} {x : ℝ} (hb : b.holds x) (h : 0 < b.lo) :
    (invPos b).holds (1/x) := by
  have p := Rat.cast_pos.mpr h |>.trans_le hb.1
  simp only [invPos,Box.holds,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le p hb.2,one_div_le_one_div_of_le (Rat.cast_pos.mpr h) hb.1⟩

/-- Tight finite-difference enclosure of U/(1-U-Z). -/
def ratioJet (U Z : Jet) : Jet :=
  let W := (1:Box)-U.val-Z.val
  let R := invPos W
  let D := R*R
  ⟨U.val*R,fun i => ((1-Z.val)*U.d i+U.val*Z.d i)*D⟩

theorem ratio_sound {U Z : Jet} {h : Fin 4 → ℝ} {u z uc zc : ℝ}
    (hu : U.Holds h u uc) (hz : Z.Holds h z zc) (hW : 0 < ((1:Box)-U.val-Z.val).lo) :
    (ratioJet U Z).Holds h (u/(1-u-z)) (uc/(1-uc-zc)) := by
  obtain ⟨ul,ur,g,hg,eg⟩ := hu
  obtain ⟨zl,zr,f,hf,ef⟩ := hz
  have one : (1:Box).holds (1:ℝ) := by change ((1:ℚ):ℝ) ≤ 1 ∧ (1:ℝ) ≤ (1:ℚ); norm_num
  have wa := Box.sub_holds (Box.sub_holds one ul) zl
  have wc := Box.sub_holds (Box.sub_holds one ur) zr
  have pa := (Rat.cast_pos.mpr hW).trans_le wa.1
  have pc := (Rat.cast_pos.mpr hW).trans_le wc.1
  have ia := invPos_holds wa hW
  have ic := invPos_holds wc hW
  let D : ℝ := (1/(1-u-z))*(1/(1-uc-zc))
  refine ⟨by have h := Box.mul_holds ul ia; simp only [div_eq_mul_inv,one_div,one_mul] at h ⊢; exact h,
           by have h := Box.mul_holds ur ic; simp only [div_eq_mul_inv,one_div,one_mul] at h ⊢; exact h,
           fun i => ((1-zc)*g i +uc*f i)*D,?_,?_⟩
  · intro i
    exact Box.mul_holds (Box.add_holds (Box.mul_holds (Box.sub_holds one zr) (hg i))
      (Box.mul_holds ur (hf i))) (Box.mul_holds ia ic)
  · calc
      _ = ((1-zc)*(u-uc)+uc*(z-zc))*D := by dsimp [D]; field_simp [pa.ne',pc.ne']; ring
      _ = ∑ i, (((1-zc)*g i+uc*f i)*D)*h i := by
        simp_rw [show ∀ i, (((1-zc)*g i+uc*f i)*D)*h i =
             ((1-zc)*(g i*h i)+uc*(f i*h i))*D by intro i; ring,
          ← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,← eg,← ef]

#print axioms frozen_sound
#print axioms ratio_sound
end KMeansCentered
