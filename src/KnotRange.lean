import RationalBox

/-! Exact range evaluation of a rational piecewise-affine table, including
constant tails and intervals crossing one or more breakpoints. -/
namespace KMeansBox
structure RowKnot where
  x : ℚ
  v0 : ℚ
  v1 : ℚ

def RowKnot.val (p : RowKnot) (e : Bool) : ℚ := if e then p.v1 else p.v0

noncomputable def affineValue (e : Bool) (x : ℝ) (l r : RowKnot) : ℝ :=
  (l.val e:ℝ)+(x-(l.x:ℝ))*((r.val e:ℝ)-(l.val e:ℝ))/((r.x:ℝ)-(l.x:ℝ))

noncomputable def walk (e : Bool) (x : ℝ) (l : RowKnot) : List RowKnot → ℝ
  | [] => l.val e
  | r::rs => if x < (r.x:ℝ) then affineValue e x l r else walk e x r rs

noncomputable def tableValue (e : Bool) (x : ℝ) (l : RowKnot) (rs : List RowKnot) :=
  if x ≤ (l.x:ℝ) then (l.val e:ℝ) else walk e x l rs

def hull (a b : Box) : Box := ⟨min a.lo b.lo,max a.hi b.hi⟩

private theorem left_hull (a b : Box) {x : ℝ} (h : a.holds x) : (hull a b).holds x :=
  ⟨(Rat.cast_le.mpr (min_le_left _ _)).trans h.1,h.2.trans (Rat.cast_le.mpr (le_max_left _ _))⟩
private theorem right_hull (a b : Box) {x : ℝ} (h : b.holds x) : (hull a b).holds x :=
  ⟨(Rat.cast_le.mpr (min_le_right _ _)).trans h.1,h.2.trans (Rat.cast_le.mpr (le_max_right _ _))⟩

def affineBox (e : Bool) (a : Box) (l r : RowKnot) : Box :=
  (Box.point (l.val e)).add ((a.sub (Box.point l.x)).mul (Box.point ((r.val e-l.val e)/(r.x-l.x))))

private theorem affine_holds (e : Bool) (a : Box) (l r : RowKnot) {x : ℝ} (h : a.holds x) :
    (affineBox e a l r).holds (affineValue e x l r) := by
  have v := Box.add_holds (Box.point_holds (l.val e)) (Box.mul_holds (Box.sub_holds h (Box.point_holds l.x))
    (Box.point_holds ((r.val e-l.val e)/(r.x-l.x))))
  simpa only [affineBox,affineValue,Rat.cast_div,Rat.cast_sub,mul_div_assoc] using v

def walkBox (e : Bool) (a : Box) (l : RowKnot) : List RowKnot → Box
  | [] => Box.point (l.val e)
  | r::rs =>
    if r.x ≤ a.lo then walkBox e a r rs
    else if a.hi < r.x then affineBox e a l r
    else hull (affineBox e ⟨a.lo,r.x⟩ l r) (walkBox e ⟨r.x,a.hi⟩ r rs)

theorem walk_holds (e : Bool) (a : Box) (l : RowKnot) (rs : List RowKnot) {x : ℝ} (h : a.holds x) :
    (walkBox e a l rs).holds (walk e x l rs) := by
  induction rs generalizing a l with
  | nil => exact Box.point_holds _
  | cons r rs ih =>
    simp only [walkBox,walk]
    by_cases right : r.x ≤ a.lo
    · rw [if_pos right,if_neg (not_lt.mpr ((Rat.cast_le.mpr right).trans h.1))]
      exact ih a r h
    rw [if_neg right]
    by_cases left : a.hi < r.x
    · rw [if_pos left,if_pos (h.2.trans_lt (Rat.cast_lt.mpr left))]
      exact affine_holds _ _ _ _ h
    rw [if_neg left]
    by_cases branch : x < (r.x:ℝ)
    · rw [if_pos branch]; exact left_hull _ _ (affine_holds _ _ _ _ ⟨h.1,branch.le⟩)
    · rw [if_neg branch]; exact right_hull _ _ (ih _ _ ⟨le_of_not_gt branch,h.2⟩)

def tableBox (e : Bool) (a : Box) (l : RowKnot) (rs : List RowKnot) :=
  if a.hi ≤ l.x then Box.point (l.val e) else if l.x < a.lo then walkBox e a l rs
  else hull (Box.point (l.val e)) (walkBox e ⟨l.x,a.hi⟩ l rs)

theorem table_holds (e : Bool) (a : Box) (l : RowKnot) (rs : List RowKnot) {x : ℝ} (h : a.holds x) :
    (tableBox e a l rs).holds (tableValue e x l rs) := by
  unfold tableBox tableValue
  by_cases left : a.hi ≤ l.x
  · rw [if_pos left,if_pos (h.2.trans (Rat.cast_le.mpr left))]; exact Box.point_holds _
  rw [if_neg left]
  by_cases right : l.x < a.lo
  · rw [if_pos right,if_neg (not_le.mpr ((Rat.cast_lt.mpr right).trans_le h.1))]
    exact walk_holds _ _ _ _ h
  rw [if_neg right]
  by_cases branch : x ≤ (l.x:ℝ)
  · rw [if_pos branch]; exact left_hull _ _ (Box.point_holds _)
  · rw [if_neg branch]; exact right_hull _ _ (walk_holds _ _ _ _ ⟨(lt_of_not_ge branch).le,h.2⟩)
end KMeansBox
