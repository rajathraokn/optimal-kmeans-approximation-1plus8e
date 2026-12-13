import KernelDomain
import RationalBox

/-! A rational, executable test of the four homogeneous tangent inequalities.
The numerical choice of the two tangent points is outside the trusted proof. -/
namespace KMeansBox
open KMeansKernel KMeansClock KMeansFrozen
namespace Box

instance : Add Box := ⟨add⟩
instance : Sub Box := ⟨sub⟩
instance : Mul Box := ⟨mul⟩
instance (n : ℕ) : OfNat Box n := ⟨point n⟩

private theorem nat_holds (n : ℕ) : (OfNat.ofNat n : Box).holds (n : ℝ) := by
  have h := point_holds (n:ℚ); simp only [Rat.cast_natCast] at h; exact h

private theorem h0 : (0:Box).holds (0:ℝ) := by simpa using nat_holds 0
private theorem h1 : (1:Box).holds (1:ℝ) := by simpa using nat_holds 1
private theorem h2 : (2:Box).holds (2:ℝ) := by simpa using nat_holds 2
private theorem h4 : (4:Box).holds (4:ℝ) := by simpa using nat_holds 4
private theorem h8 : (8:Box).holds (8:ℝ) := by simpa using nat_holds 8
private theorem h9 : (9:Box).holds (9:ℝ) := by simpa using nat_holds 9

end Box

private def rowTerm {K : Type*} [Add K] [Sub K] [Mul K] [OfNat K 0] [OfNat K 1] [OfNat K 2]
    (pos inv : K → K) (e b : Bool) (U Z W t τ a P y : K) : K :=
  let α := if e then 1-τ else 1
  let s : K := if e then 1 else 0
  let j : K := if b then 1 else 0
  let D := inv (1-τ*t)
  let A := U*U
  let B := W*W
  let r := α*(U+Z)
  let base := U+r*D
  let gain := pos (Z*Z-a*A)
  let line := a*A+2*P*y*B
  let row := (1-t)*(base*base)+t*line+s*P*(1-y*t)*(B+A)-(1-t)*gain
  let deriv := (0-A)+line-s*P*y*(B+A)+gain+
    (2*U*r)*((τ-1)*(D*D))+(r*r)*((2*τ-1-τ*t)*(D*D*D))
  row+deriv*(j-t)

set_option maxHeartbeats 1500000 in
private theorem row_eq (e b : Bool) (U Z W t τ a P y : ℝ) :
    rowTerm (max 0) (fun d : ℝ => 1/d) e b U Z W t τ a P y =
    tangent e b U Z W t τ a P y := by
  cases e <;> cases b <;>
    simp only [rowTerm,tangent,homRow,gradient,bit,factor,Bool.false_eq_true,ite_false,ite_true,
      div_eq_mul_inv,← inv_pow,one_mul] <;> ring

def rowBox := @rowTerm Box _ _ _ _ _ _ Box.posPart Box.invHalf

private theorem row_holds (e b : Bool) {U Z W t τ a P y : ℝ} {Ub Zb Wb tb τb ab Pb yb : Box}
    (hU : Ub.holds U) (hZ : Zb.holds Z) (hW : Wb.holds W) (ht : tb.holds t)
    (hτ : τb.holds τ) (ha : ab.holds a) (hP : Pb.holds P) (hy : yb.holds y)
    (hd : 1/2 ≤ 1-τ*t) :
    (rowBox e b Ub Zb Wb tb τb ab Pb yb).holds (tangent e b U Z W t τ a P y) := by
  rw [← row_eq]
  have α : (if e then 1-τb else (1:Box)).holds (if e then 1-τ else 1) := by
    cases e <;> first | exact Box.h1 | exact Box.sub_holds Box.h1 hτ
  have bitH (c : Bool) : (if c then (1:Box) else 0).holds (if c then (1:ℝ) else 0) := by
    cases c <;> first | exact Box.h0 | exact Box.h1
  have D := Box.invHalf_holds (Box.sub_holds Box.h1 (Box.mul_holds hτ ht)) hd
  have A := Box.mul_holds hU hU
  have B := Box.mul_holds hW hW
  have r := Box.mul_holds α (Box.add_holds hU hZ)
  have base := Box.add_holds hU (Box.mul_holds r D)
  have gain := Box.posPart_holds (Box.sub_holds (Box.mul_holds hZ hZ) (Box.mul_holds ha A))
  have line := Box.add_holds (Box.mul_holds ha A) (Box.mul_holds (Box.mul_holds
    (Box.mul_holds Box.h2 hP) hy) B)
  have sP := Box.mul_holds (bitH e) hP
  have BA := Box.add_holds B A
  have oneT := Box.sub_holds Box.h1 ht
  have row := Box.sub_holds (Box.add_holds (Box.add_holds (Box.mul_holds oneT (Box.mul_holds base base))
    (Box.mul_holds ht line)) (Box.mul_holds (Box.mul_holds sP (Box.sub_holds Box.h1 (Box.mul_holds hy ht))) BA))
    (Box.mul_holds oneT gain)
  have D2 := Box.mul_holds D D
  have g0 := Box.add_holds (Box.sub_holds (Box.add_holds (Box.sub_holds Box.h0 A) line)
    (Box.mul_holds (Box.mul_holds sP hy) BA)) gain
  have g1 := Box.mul_holds (Box.mul_holds (Box.mul_holds Box.h2 hU) r)
    (Box.mul_holds (Box.sub_holds hτ Box.h1) D2)
  have g2 := Box.mul_holds (Box.mul_holds r r) (Box.mul_holds (Box.sub_holds (Box.sub_holds
    (Box.mul_holds Box.h2 hτ) Box.h1) (Box.mul_holds hτ ht)) (Box.mul_holds D2 D))
  exact Box.add_holds row (Box.mul_holds (Box.add_holds (Box.add_holds g0 g1) g2) (Box.sub_holds (bitH b) ht))

structure Inputs where
  x : Box
  v : Box
  u : Box
  z : Box
  fu : Box
  fz : Box

def gap (B : Inputs) (t t' : ℚ) (e e' b b' : Bool) : Box :=
  let W := 1-B.u-B.z
  let w := (1-B.x)*B.v
  let y := B.x+w
  let J := Box.momentBox 1 B.x
  let I := 1-Box.momentBox 0 B.x
  let τ := Box.point (21/25)*J
  let P := 4*J
  let a := 1+8*I+2*P*w
  let first := rowBox e b B.u B.z W (Box.point t) τ a P y
  let second := rowBox e' b' B.z B.u W (Box.point t') τ a P y
  let rhs := 2*(9+2*P*(w*w))*(W*W)+B.fu*(B.z*B.z-W*W)+B.fz*(B.u*B.u-W*W)
  first+second-rhs

def accepts (B : Inputs) (t t' : ℚ) (e e' : Bool) : Bool :=
  [false,true].all fun b => [false,true].all fun b' => (gap B t t' e e' b b').hi ≤ 0

/-- Acceptance proves the actual four inequalities on every enclosed point.
Multiplier intervals may be supplied by an enclosing affine segment or a tail. -/
theorem accepts_sound (B : Inputs) (t t' : ℚ) (e e' : Bool) (x v U Z : ℝ)
    (hl : 0 ≤ B.x.lo) (hH : B.x.hi ≤ 1)
    (hx : B.x.holds x) (hv : B.v.holds v) (hU : B.u.holds U) (hZ : B.z.holds Z)
    (hf : B.fu.holds (multiplier e (U/(1-U-Z)))) (hf' : B.fz.holds (multiplier e' (Z/(1-U-Z))))
    (hT : t ≤ 1) (hT' : t' ≤ 1)
    (ok : accepts B t t' e e' = true) :
    let W := 1-U-Z
    let w := (1-x)*v
    let y := x+w
    let τ := 21/25*slope x
    let P := 4*slope x
    let a := 1+8*value x+2*P*w
    ∀ b b', tangent e b U Z W t τ a P y+tangent e' b' Z U W t' τ a P y ≤
       2*(9+2*P*w^2)*W^2+multiplier e (U/W)*(Z^2-W^2)+multiplier e' (Z/W)*(U^2-W^2) := by
  intro W w y τ P a b b'
  have nz : 0 ≤ x := (show (0:ℝ) ≤ B.x.lo by exact_mod_cast hl).trans hx.1
  obtain ⟨_,_,js,jl⟩ := envelopes x nz
  have den (p : ℚ) (h : p ≤ 1) : 1/2 ≤ 1-τ*p := by
    have H : (p:ℝ) ≤ 1 := by exact_mod_cast h
    have τ0 : 0 ≤ τ := by dsimp [τ]; positivity
    have τ1 : τ ≤ 1/2 := by dsimp [τ]; linarith
    linarith only [mul_le_mul_of_nonneg_left H τ0,τ1]
  have hi : (1-Box.momentBox 0 B.x).holds (value x) := by
    rw [(moment_clocks x).1]
    exact Box.sub_holds Box.h1 (Box.moment_holds 0 hx hl hH)
  have hj : (Box.momentBox 1 B.x).holds (slope x) := by
    rw [(moment_clocks x).2]; exact Box.moment_holds 1 hx hl hH
  have htau : (Box.point (21/25)*Box.momentBox 1 B.x).holds τ := by
    apply Box.mul_holds _ hj
    norm_num [Box.holds,Box.point]
  have Pbox := Box.mul_holds Box.h4 hj
  have Wbox := Box.sub_holds (Box.sub_holds Box.h1 hU) hZ
  have wbox := Box.mul_holds (Box.sub_holds Box.h1 hx) hv
  have ybox := Box.add_holds hx wbox
  have abox := Box.add_holds (Box.add_holds Box.h1 (Box.mul_holds Box.h8 hi))
    (Box.mul_holds (Box.mul_holds Box.h2 Pbox) wbox)
  have l := row_holds e b hU hZ Wbox (Box.point_holds t) htau abox Pbox ybox (den t hT)
  have r := row_holds e' b' hZ hU Wbox (Box.point_holds t') htau abox Pbox ybox (den t' hT')
  have upper : (gap B t t' e e' b b').hi ≤ 0 := by
    simp only [accepts,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases b <;> cases b' <;> tauto
  let rhs := 2*(9+2*P*w^2)*W^2+multiplier e (U/W)*(Z^2-W^2)+multiplier e' (Z/W)*(U^2-W^2)
  have cert : (gap B t t' e e' b b').holds
      (tangent e b U Z W t τ a P y+tangent e' b' Z U W t' τ a P y-rhs) := by
    unfold gap rhs
    simp only [pow_two]
    apply Box.sub_holds (Box.add_holds l r)
    have W2 := Box.mul_holds Wbox Wbox
    have budget := Box.mul_holds (Box.mul_holds Box.h2 (Box.add_holds Box.h9
      (Box.mul_holds (Box.mul_holds Box.h2 Pbox) (Box.mul_holds wbox wbox)))) W2
    exact Box.add_holds (Box.add_holds budget (Box.mul_holds hf (Box.sub_holds (Box.mul_holds hZ hZ) W2)))
      (Box.mul_holds hf' (Box.sub_holds (Box.mul_holds hU hU) W2))
  exact sub_nonpos.mp (cert.2.trans (by exact_mod_cast upper))

#print axioms accepts_sound
end KMeansBox
