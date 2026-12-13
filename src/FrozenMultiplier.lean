import TubeClock
import KnotRange

/-! Frozen multipliers from cp2r.npy. Each knot and both values are
the exact dyadic rational obtained from the stored IEEE binary64 bit pattern.
Interpolation is affine in the radius, with constant left and right tails. -/
namespace KMeansFrozen
open KMeansFCI
noncomputable section

private structure Knot where
  x : ℝ
  v0 : ℝ
  v1 : ℝ

private def Knot.val (k : Knot) (e : Bool) := if e then k.v1 else k.v0
/-- Use the same frozen literals in the real proof and the executable rational table. -/
local macro "frozen_knot " k:ident q:ident "[" x:term "," a:term "," b:term "]" : command =>
  `(section
      private def $k : Knot := ⟨$x,$a,$b⟩
      private def $q : KMeansBox.RowKnot := ⟨$x,$a,$b⟩
    end)

frozen_knot k0 q0 [0, 6428888468071383/1125899906842624, 6428888468071383/1125899906842624]
frozen_knot k1 q1 [3602879701896397/18014398509481984, 1714182608167895/281474976710656, 6890507429876859/1125899906842624]
frozen_knot k2 q2 [3602879701896397/9007199254740992, 1975954336508805/281474976710656, 3935020174414971/562949953421312]
frozen_knot k3 q3 [5404319552844595/9007199254740992, 8973422257535713/1125899906842624, 7464716382366597/1125899906842624]
frozen_knot k4 q4 [3152519739159347/4503599627370496, 4588042120383693/562949953421312, 3704210693512233/562949953421312]
frozen_knot k5 q5 [3602879701896397/4503599627370496, 2246170314151035/281474976710656, 3844948181867561/562949953421312]
frozen_knot k6 q6 [8106479329266893/9007199254740992, 2476979795053773/281474976710656, 2367204554136617/281474976710656]
frozen_knot k7 q7 [1, 9, 4869517097094349/562949953421312]
frozen_knot k8 q8 [2476979795053773/2251799813685248, 2589569785738035/281474976710656, 5021513584518103/562949953421312]
frozen_knot k9 q9 [5404319552844595/4503599627370496, 2547348539231437/281474976710656, 2617717283409101/281474976710656]
frozen_knot k10 q10 [3039929748475085/2251799813685248, 2659938529915699/281474976710656, 1311673391471657/140737488355328]
frozen_knot k11 q11 [3/2, 678354693872681/70368744177664, 5573204538870989/562949953421312]
frozen_knot k12 q12 [7/4, 2980820003365847/281474976710656, 3191926235898839/281474976710656]
frozen_knot k13 q13 [2, 3673248446074061/281474976710656, 3473401212609495/281474976710656]
frozen_knot k14 q14 [5/2, 7965741840911565/562949953421312, 8269734815759073/562949953421312]
frozen_knot k15 q15 [3, 4025092166962381/281474976710656, 8601875288277647/562949953421312]
frozen_knot k16 q16 [4, 8145885826006385/562949953421312, 2316539058328699/140737488355328]
frozen_knot k17 q17 [5, 4095460911140045/281474976710656, 2538904289930117/140737488355328]
frozen_knot k18 q18 [7, 8235957818553795/562949953421312, 755408468747223/35184372088832]
frozen_knot k19 q19 [10, 5201657569612923/562949953421312, 2118802887189463/70368744177664]

private def interpolate (e : Bool) (u : ℝ) (l r : Knot) :=
  l.val e + (u-l.x)*(r.val e-l.val e)/(r.x-l.x)

def tail (e : Bool) : ℝ := k19.val e

def multiplier (e : Bool) (u : ℝ) : ℝ :=
  if u ≤ k0.x then k0.val e
  else if u < k1.x then interpolate e u k0 k1
  else if u < k2.x then interpolate e u k1 k2
  else if u < k3.x then interpolate e u k2 k3
  else if u < k4.x then interpolate e u k3 k4
  else if u < k5.x then interpolate e u k4 k5
  else if u < k6.x then interpolate e u k5 k6
  else if u < k7.x then interpolate e u k6 k7
  else if u < k8.x then interpolate e u k7 k8
  else if u < k9.x then interpolate e u k8 k9
  else if u < k10.x then interpolate e u k9 k10
  else if u < k11.x then interpolate e u k10 k11
  else if u < k12.x then interpolate e u k11 k12
  else if u < k13.x then interpolate e u k12 k13
  else if u < k14.x then interpolate e u k13 k14
  else if u < k15.x then interpolate e u k14 k15
  else if u < k16.x then interpolate e u k15 k16
  else if u < k17.x then interpolate e u k16 k17
  else if u < k18.x then interpolate e u k17 k18
  else if u < k19.x then interpolate e u k18 k19
  else tail e

theorem on_tail (e : Bool) (u : ℝ) (hu : 10 ≤ u) : multiplier e u = tail e := by
  unfold multiplier
  rw [if_neg (by change ¬ u ≤ (0 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (3602879701896397/18014398509481984 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (3602879701896397/9007199254740992 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (5404319552844595/9007199254740992 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (3152519739159347/4503599627370496 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (3602879701896397/4503599627370496 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (8106479329266893/9007199254740992 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (1 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (2476979795053773/2251799813685248 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (5404319552844595/4503599627370496 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (3039929748475085/2251799813685248 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (3/2 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (7/4 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (2 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (5/2 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (3 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (4 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (5 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (7 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (10 : ℝ); linarith)]

theorem tail_bounds : 9239/1000 ≤ tail false ∧ tail false ≤ 37/4 ∧
    30 ≤ tail true ∧ tail true ≤ 31 := by
  norm_num [tail,Knot.val,k19]

/-- The first affine segment controls all small-radius multiplier penalties. -/
theorem origin_bounds (e : Bool) (u : ℝ) (hu : 0 ≤ u) (hU : u ≤ 1/16) :
    0 ≤ multiplier e u ∧ multiplier e u ≤ 6 := by
  unfold multiplier
  by_cases h : u ≤ k0.x
  · rw [if_pos h]; cases e <;> norm_num [k0,Knot.val]
  · rw [if_neg h,if_pos (show u < k1.x by change u < 3602879701896397/18014398509481984; linarith)]
    cases e <;> norm_num [interpolate,k0,k1,Knot.val] <;> constructor <;> linarith

theorem first_segment_bounds (e : Bool) (u : ℝ) (hu : 0 ≤ u) (hU : u ≤ 3/16) :
    5 ≤ multiplier e u ∧ multiplier e u ≤ 25/4 := by
  unfold multiplier
  by_cases h : u ≤ k0.x
  · rw [if_pos h]; cases e <;> norm_num [k0,Knot.val]
  · rw [if_neg h,if_pos (show u < k1.x by change u < 3602879701896397/18014398509481984; linarith)]
    cases e <;> norm_num [interpolate,k0,k1,Knot.val] <;> constructor <;> linarith

theorem on_tube (u : ℝ) (hu : |u-1| ≤ 31/1000) : multiplier false u = KMeansTube.f0 u := by
  obtain ⟨lo,hi⟩ := abs_le.mp hu
  unfold multiplier
  rw [if_neg (by change ¬ u ≤ (0 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (3602879701896397/18014398509481984 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (3602879701896397/9007199254740992 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (5404319552844595/9007199254740992 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (3152519739159347/4503599627370496 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (3602879701896397/4503599627370496 : ℝ); linarith)]
  rw [if_neg (by change ¬ u < (8106479329266893/9007199254740992 : ℝ); linarith)]
  by_cases left : u < 1
  · rw [if_pos (show u < k7.x from left)]
    simp [KMeansTube.f0,KMeansTube.slope,left.le,interpolate,Knot.val,k6,k7,
      KMeansTube.leftSlope,KMeansTube.xL,KMeansTube.fL]
    ring
  · rw [if_neg (show ¬u < k7.x from left),if_pos (by change u < 2476979795053773/2251799813685248; linarith)]
    by_cases eq : u=1
    · subst u; norm_num [KMeansTube.f0,interpolate,Knot.val,k7,k8]
    · have h : ¬u ≤ 1 := by order
      simp [KMeansTube.f0,KMeansTube.slope,h,interpolate,Knot.val,k7,k8,
        KMeansTube.rightSlope,KMeansTube.xR,KMeansTube.fR]
      ring

private def rows : List KMeansBox.RowKnot := [q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19]

def multiplierBox (e : Bool) (a : KMeansBox.Box) := KMeansBox.tableBox e a q0 rows

set_option maxHeartbeats 1500000 in
private theorem table_agrees (e : Bool) (u : ℝ) :
    KMeansBox.tableValue e u q0 rows = multiplier e u := by
  cases e <;> simp (config := {maxSteps := 100000}) only [KMeansBox.tableValue, KMeansBox.walk,
    KMeansBox.affineValue, KMeansBox.RowKnot.val, rows, multiplier, interpolate, tail, Knot.val,
    k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,
    q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,
    Bool.false_eq_true,if_false,if_true,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero]

theorem multiplierBox_holds (e : Bool) (a : KMeansBox.Box) {u : ℝ} (h : a.holds u) :
    (multiplierBox e a).holds (multiplier e u) := by
  rw [← table_agrees]; exact KMeansBox.table_holds _ _ _ _ h

#print axioms multiplierBox_holds
#print axioms on_tail
#print axioms on_tube
end
end KMeansFrozen
