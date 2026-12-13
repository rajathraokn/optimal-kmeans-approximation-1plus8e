import Centered

namespace KMeansCentered
open KMeansBox
open scoped BigOperators

def sorted (l : RowKnot) : List RowKnot → Prop
  | [] => True
  | r::rs => l.x < r.x ∧ sorted r rs

def affineSlope (e : Bool) (l r : RowKnot) : ℚ := (r.val e-l.val e)/(r.x-l.x)

def walkSlope (e : Bool) (B : Box) (l : RowKnot) : List RowKnot → Box
  | [] => 0
  | r::rs =>
    if r.x ≤ B.lo then walkSlope e B r rs
    else if B.hi ≤ r.x then Box.point (affineSlope e l r)
    else hull (Box.point (affineSlope e l r)) (walkSlope e ⟨r.x,B.hi⟩ r rs)

def tableSlope (e : Bool) (B : Box) (l : RowKnot) (rs : List RowKnot) : Box :=
  if B.hi ≤ l.x then 0 else if l.x ≤ B.lo then walkSlope e B l rs
  else hull 0 (walkSlope e ⟨l.x,B.hi⟩ l rs)

private def Sec (B : Box) (f : ℝ → ℝ) (u v : ℝ) :=
  ∃ k : ℝ, B.holds k ∧ f v - f u = k*(v-u)

private theorem hull_left {B C : Box} {x : ℝ} (h : B.holds x) : (hull B C).holds x := by
  simpa only [hull,Box.holds,Rat.cast_min,Rat.cast_max] using
    And.intro ((min_le_left (B.lo:ℝ) (C.lo:ℝ)).trans h.1)
      (h.2.trans (le_max_left (B.hi:ℝ) (C.hi:ℝ)))

private theorem hull_right {B C : Box} {x : ℝ} (h : C.holds x) : (hull B C).holds x := by
  simpa only [hull,Box.holds,Rat.cast_min,Rat.cast_max] using
    And.intro ((min_le_right (B.lo:ℝ) (C.lo:ℝ)).trans h.1)
      (h.2.trans (le_max_right (B.hi:ℝ) (C.hi:ℝ)))

private theorem sec_weaken {B C : Box} {f : ℝ → ℝ} {u v : ℝ} (h : Sec B f u v)
    (w : ∀ t, B.holds t → C.holds t) : Sec C f u v := by
  obtain ⟨k,hk,eq⟩ := h; exact ⟨k,w k hk,eq⟩

private theorem sec_join {B C : Box} {f : ℝ → ℝ} {u m v : ℝ}
    (um : u<m) (mv : m≤v) (l : Sec B f u m) (r : Sec C f m v) : Sec (hull B C) f u v := by
  obtain ⟨a,ha,ea⟩ := l; obtain ⟨b,hb,eb⟩ := r
  let T := hull B C
  have ha' : T.holds a := hull_left ha
  have hb' : T.holds b := hull_right hb
  have den : 0 < v-u := by linarith
  refine ⟨(f v-f u)/(v-u),⟨(le_div_iff₀ den).2 ?_,(div_le_iff₀ den).2 ?_⟩,by field_simp⟩
  · have l := mul_le_mul_of_nonneg_right ha'.1 (sub_nonneg.mpr um.le)
    have r := mul_le_mul_of_nonneg_right hb'.1 (sub_nonneg.mpr mv)
    change (T.lo:ℝ)*(v-u) ≤ _
    linarith only [ea,eb,l,r]
  · have l := mul_le_mul_of_nonneg_right ha'.2 (sub_nonneg.mpr um.le)
    have r := mul_le_mul_of_nonneg_right hb'.2 (sub_nonneg.mpr mv)
    change _ ≤ (T.hi:ℝ)*(v-u)
    linarith only [ea,eb,l,r]

private theorem walk_at (e : Bool) (l : RowKnot) (rs : List RowKnot) (s : sorted l rs) :
    walk e l.x l rs = l.val e := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    rw [walk,ite_eq_left (Rat.cast_lt.mpr s.1)]
    simp [affineValue]

private theorem affine_right (e : Bool) (l r : RowKnot) (s : l.x < r.x) :
    affineValue e r.x l r = r.val e := by
  unfold affineValue
  field_simp [sub_ne_zero.mpr (Rat.cast_lt.mpr s).ne']
  ring

private theorem affine_sec (e : Bool) (l r : RowKnot) (u v : ℝ) :
    Sec (Box.point (affineSlope e l r)) (fun t => affineValue e t l r) u v := by
  refine ⟨_,Box.point_holds _,?_⟩
  simp only [affineValue,affineSlope,Rat.cast_div,Rat.cast_sub]
  ring

private theorem zero_mem' : (0:Box).holds (0:ℝ) := by
  change ((0:ℚ):ℝ) ≤ 0 ∧ (0:ℝ) ≤ (0:ℚ); norm_num

private theorem walk_sec (e : Bool) (B : Box) (l : RowKnot) (rs : List RowKnot)
    (sorted' : sorted l rs) (u v : ℝ) (hu : B.holds u) (hv : B.holds v) (ord : u≤v) :
    Sec (walkSlope e B l rs) (fun t => walk e t l rs) u v := by
  induction rs generalizing B l u v with
  | nil => exact ⟨0,zero_mem',by simp [walk]⟩
  | cons r rs ih =>
    let F := fun t => walk e t l (r::rs)
    have left (t : ℝ) (ht : t≤(r.x:ℝ)) : F t = affineValue e t l r := by
      rcases lt_or_eq_of_le ht with lt | eq
      · exact ite_eq_left lt
      · subst t
        simp only [F,walk,lt_self_iff_false,ite_false,walk_at _ _ _ sorted'.2,
          affine_right _ _ _ sorted'.1]
    have right (t : ℝ) (ht : (r.x:ℝ)≤t) : F t = walk e t r rs := ite_eq_right (not_lt.mpr ht)
    have ls (u v : ℝ) (hu : u≤(r.x:ℝ)) (hv : v≤(r.x:ℝ)) :
        Sec (Box.point (affineSlope e l r)) F u v := by
      simpa only [Sec,left u hu,left v hv] using affine_sec e l r u v
    have rr (B' : Box) (u v : ℝ) (hu : B'.holds u) (hv : B'.holds v)
        (ru : (r.x:ℝ)≤u) (rv : (r.x:ℝ)≤v) (uv : u≤v) :
        Sec (walkSlope e B' r rs) F u v := by
      simpa only [Sec,right u ru,right v rv] using ih B' r sorted'.2 u v hu hv uv
    change Sec _ F u v
    simp only [walkSlope]
    by_cases h : r.x ≤ B.lo
    · rw [ite_eq_left h]
      exact rr B u v hu hv ((Rat.cast_le.mpr h).trans hu.1) ((Rat.cast_le.mpr h).trans hv.1) ord
    rw [ite_eq_right h]
    by_cases k : B.hi ≤ r.x
    · rw [ite_eq_left k]; exact ls u v (hu.2.trans (Rat.cast_le.mpr k)) (hv.2.trans (Rat.cast_le.mpr k))
    rw [ite_eq_right k]
    by_cases vl : v≤(r.x:ℝ)
    · exact sec_weaken (ls u v (ord.trans vl) vl) fun _ hx => hull_left hx
    by_cases ur : (r.x:ℝ)≤u
    · exact sec_weaken (rr ⟨r.x,B.hi⟩ u v ⟨ur,hu.2⟩ ⟨ur.trans ord,hv.2⟩ ur (ur.trans ord) ord)
        fun _ hx => hull_right hx
    have rv := (lt_of_not_ge vl).le
    exact sec_join (lt_of_not_ge ur) rv (ls u r.x (le_of_not_ge ur) le_rfl)
      (rr ⟨r.x,B.hi⟩ r.x v ⟨le_rfl,rv.trans hv.2⟩ ⟨rv,hv.2⟩ le_rfl rv rv)

theorem table_secant (e : Bool) (B : Box) (l : RowKnot) (rs : List RowKnot)
    (hs : sorted l rs) (u v : ℝ) (hu : B.holds u) (hv : B.holds v) :
    ∃ k : ℝ, (tableSlope e B l rs).holds k ∧
      tableValue e u l rs - tableValue e v l rs = k*(u-v) := by
  let F := fun x => tableValue e x l rs
  have ls (u v : ℝ) (ul : u≤l.x) (vl : v≤l.x) : Sec 0 F u v :=
    ⟨0,zero_mem',by simp only [F,tableValue,ite_eq_left ul,ite_eq_left vl,sub_self,zero_mul]⟩
  have right (x : ℝ) (hx : (l.x:ℝ)≤x) : F x = walk e x l rs := by
    rcases lt_or_eq_of_le hx with lt | eq
    · exact ite_eq_right (not_le.mpr lt)
    · subst x; simp [F,tableValue,walk_at _ _ _ hs]
  have rr (B' : Box) (u v : ℝ) (hu : B'.holds u) (hv : B'.holds v)
      (lu : (l.x:ℝ)≤u) (lv : (l.x:ℝ)≤v) (uv : u≤v) : Sec (walkSlope e B' l rs) F u v := by
    simpa only [Sec,right u lu,right v lv] using walk_sec e B' l rs hs u v hu hv uv
  have ordered (u v : ℝ) (hu : B.holds u) (hv : B.holds v) (uv : u≤v) :
      Sec (tableSlope e B l rs) F u v := by
    unfold tableSlope
    split_ifs with h k
    · exact ls u v (hu.2.trans (Rat.cast_le.mpr h)) (hv.2.trans (Rat.cast_le.mpr h))
    · exact rr B u v hu hv ((Rat.cast_le.mpr k).trans hu.1) ((Rat.cast_le.mpr k).trans hv.1) uv
    by_cases vl : v≤(l.x:ℝ)
    · exact sec_weaken (ls u v (uv.trans vl) vl) fun _ hx => hull_left hx
    by_cases lu : (l.x:ℝ)≤u
    · exact sec_weaken (rr ⟨l.x,B.hi⟩ u v ⟨lu,hu.2⟩ ⟨lu.trans uv,hv.2⟩ lu (lu.trans uv) uv)
        fun _ hx => hull_right hx
    have lv := (lt_of_not_ge vl).le
    exact sec_join (lt_of_not_ge lu) lv (ls u l.x (le_of_not_ge lu) le_rfl)
      (rr ⟨l.x,B.hi⟩ l.x v ⟨le_rfl,lv.trans hv.2⟩ ⟨lv,hv.2⟩ le_rfl lv lv)
  rcases le_total v u with vu | uv
  · exact ordered v u hv hu vu
  · obtain ⟨s,hs',eq⟩ := ordered u v hu hv uv
    exact ⟨s,hs',by change F u-F v = _; linarith only [eq]⟩

#print axioms table_secant
end KMeansCentered
