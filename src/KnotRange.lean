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

def affineBox (e : Bool) (a : Box) (l r : RowKnot) : Box :=
  (Box.point (l.val e)).add ((a.sub (Box.point l.x)).mul (Box.point ((r.val e-l.val e)/(r.x-l.x))))

def walkBox (e : Bool) (a : Box) (l : RowKnot) : List RowKnot → Box
  | [] => Box.point (l.val e)
  | r::rs =>
    if r.x ≤ a.lo then walkBox e a r rs
    else if a.hi < r.x then affineBox e a l r
    else hull (affineBox e ⟨a.lo,r.x⟩ l r) (walkBox e ⟨r.x,a.hi⟩ r rs)

def tableBox (e : Bool) (a : Box) (l : RowKnot) (rs : List RowKnot) :=
  if a.hi ≤ l.x then Box.point (l.val e) else if l.x < a.lo then walkBox e a l rs
  else hull (Box.point (l.val e)) (walkBox e ⟨l.x,a.hi⟩ l rs)

end KMeansBox
