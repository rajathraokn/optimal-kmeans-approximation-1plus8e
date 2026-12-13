import KernelOrigin

/-! Compact coordinates and a precise remaining obligation for (5).
Only the three ordered type blocks, outside the three proved regions, are
needed. The four tests in the obligation are homogeneous tangent endpoints.
Positive W covers every finite pair of original radii. -/
namespace KMeansKernel
open KMeansFCI KMeansFrozen KMeansClock
noncomputable section

def bit (e : Bool) : ℝ := if e then 1 else 0
def factor (e : Bool) (τ : ℝ) := if e then 1-τ else 1

def homRow (e : Bool) (U Z W q τ a P y : ℝ) :=
  (1-q)*(U+factor e τ*((U+Z)/(1-τ*q)))^2+q*(a*U^2+2*P*y*W^2)+
    bit e*P*(1-y*q)*(W^2+U^2)-(1-q)*max 0 (Z^2-a*U^2)

def gradient (e : Bool) (U Z W t τ a P y : ℝ) :=
  -U^2+a*U^2+2*P*y*W^2-bit e*P*y*(W^2+U^2)+max 0 (Z^2-a*U^2)+
    (2*U*factor e τ*(U+Z))*((τ-1)/(1-τ*t)^2)+
    (factor e τ*(U+Z))^2*((2*τ-1-τ*t)/(1-τ*t)^3)

def tangent (e b : Bool) (U Z W t τ a P y : ℝ) :=
  homRow e U Z W t τ a P y+gradient e U Z W t τ a P y*(bit b-t)

private theorem scaled_max (w u z a : ℝ) :
    max 0 ((w*z)^2-a*(w*u)^2)=w^2*max 0 (z^2-a*u^2) := by
  rw [mul_max_of_nonneg _ _ (sq_nonneg w),mul_zero]
  congr 1; ring

private theorem scale_row (e : Bool) (w u z q τ a P y : ℝ) :
    homRow e (w*u) (w*z) w q τ a P y=w^2*relaxed e u z q τ a P y := by
  cases e <;> simp only [homRow,scaled_max,relaxed,endpoint,factor,bit,
    Bool.false_eq_true,if_false,if_true] <;> ring

private theorem scale_tangent (e b : Bool) (w u z t τ a P y : ℝ) :
    tangent e b (w*u) (w*z) w t τ a P y=w^2*tangent e b u z 1 t τ a P y := by
  have g : gradient e (w*u) (w*z) w t τ a P y=w^2*gradient e u z 1 t τ a P y := by
    simp only [gradient,scaled_max]; ring
  have r := scale_row e w u z t τ a P y
  have base := scale_row e 1 u z t τ a P y
  simp only [one_mul,one_pow] at base
  unfold tangent; rw [g,r,base]; ring

private theorem tangent_max (e : Bool) (u z q t τ a P y : ℝ) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (ht : 0 ≤ τ) (hT : τ ≤ 2/3) (hq : 0 ≤ q) (hQ : q ≤ 1) (h : 0 ≤ t) (h' : t ≤ 1) :
    relaxed e u z q τ a P y ≤ max (tangent e false u z 1 t τ a P y) (tangent e true u z 1 t τ a P y) := by
  have base := scale_row e 1 u z t τ a P y
  simp only [one_mul,one_pow] at base
  unfold tangent
  rw [base]
  simpa only [gradient,factor,bit,Bool.false_eq_true,if_false,if_true,one_pow,mul_one] using
    relaxed_tangent_bound e u z q t τ a P y hu hz ht hT hq hQ h h'

def ordered (e e' : Bool) (U Z : ℝ) := (e=false ∧ e'=true) ∨ (e=e' ∧ U ≤ Z)

def localTube (e e' : Bool) (u z w : ℝ) :=
  e=false ∧ e'=false ∧ w ≤ 31/1000 ∧ |u-1| ≤ 31/1000 ∧ |z-1| ≤ 31/1000

/-- This is the outstanding certified box problem. It accepts a separate
rational tangency point for each oriented row, as in the frozen driver. -/
def remaining : Prop :=
  ∀ (e e' : Bool) (x v U Z : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ v → v ≤ 1 →
    0 ≤ U → 0 ≤ Z → U+Z<1 → ordered e e' U Z →
    let W := 1-U-Z
    let w := (1-x)*v
    let y := x+w
    let τ := 21/25*slope x
    let P := 4*slope x
    let a := 1+8*value x+2*P*w
    ¬ localTube e e' (U/W) (Z/W) w → ¬ (10 ≤ U/W ∧ 10 ≤ Z/W) →
    ¬ (U/W ≤ 1/16 ∧ Z/W ≤ 1/16) →
    ∃ t t' : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ ∀ b b' : Bool,
      tangent e b U Z W t τ a P y+tangent e' b' Z U W t' τ a P y ≤
        2*(9+2*P*w^2)*W^2+multiplier e (U/W)*(Z^2-W^2)+multiplier e' (Z/W)*(U^2-W^2)

private theorem checked_ordered (boxes : remaining) (e e' : Bool) (x y u z q p : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hY : y ≤ 1) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hq : 0 ≤ q) (hQ : q ≤ 1) (hp : 0 ≤ p) (hP : p ≤ 1) (order : ordered e e' u z) :
    let τ := 21/25*slope x
    let P := 4*slope x
    let a := 1+8*value x+2*P*(y-x)
    relaxed e u z q τ a P y+relaxed e' z u p τ a P y ≤
      2*(9+2*P*(y-x)^2)+(multiplier e u*(z^2-1)+multiplier e' z*(u^2-1)) := by
  let w := y-x
  let τ := 21/25*slope x
  let P := 4*slope x
  let a := 1+8*value x+2*P*w
  have hX := hxy.trans hY
  have add : x+w=y := by dsimp [w]; ring
  have actual : 1+8*value x+8*slope x*w=a := by dsimp [a,P]; ring
  by_cases tube : localTube e e' u z w
  · obtain ⟨rfl,rfl,hw,uu,zz⟩ := tube
    have result := KMeansTube.explicit_tube_certificate x w u z q p hx hX (sub_nonneg.mpr hxy)
      hw uu zz hq hQ hp hP
    rw [add,actual,← on_tube u uu,← on_tube z zz] at result
    exact result
  by_cases tail : 10 ≤ u ∧ 10 ≤ z
  · have result := KMeansTail.all_types_on_tail e e' x y u z q p hx hxy hY tail.1 tail.2 hq hQ hp hP
    change 1+8*value x+8*slope x*(y-x)=a at actual
    rw [actual] at result; exact result
  by_cases origin : u ≤ 1/16 ∧ z ≤ 1/16
  · have result := KMeansOrigin.all_types_at_origin e e' x y u z q p hx hxy hY hu origin.1 hz origin.2 hq hQ hp hP
    change 1+8*value x+8*slope x*(y-x)=a at actual
    rw [actual] at result; exact result
  let W := 1/(1+u+z)
  have wp : 0<W := by dsimp [W]; positivity
  have affine : 1-W*u-W*z=W := by dsimp [W]; field_simp [show 1+u+z≠0 by linarith]; ring
  have normU : W*u/W=u := by field_simp
  have normZ : W*z/W=z := by field_simp
  let v := if x=1 then 0 else w/(1-x)
  have vp : 0 ≤ v ∧ v ≤ 1 ∧ (1-x)*v=w := by
    by_cases atEnd : x=1
    · have eq : y=1 := by linarith
      simp [v,atEnd,w,eq]
    · have d : 0<1-x := sub_pos.mpr (lt_of_le_of_ne hX atEnd)
      rw [show v=w/(1-x) from if_neg atEnd]
      exact ⟨div_nonneg (sub_nonneg.mpr hxy) d.le, (div_le_one d).mpr (by dsimp [w]; linarith),by field_simp⟩
  have ord : ordered e e' (W*u) (W*z) := by
    rcases order with a | ⟨a,b⟩
    · exact Or.inl a
    · exact Or.inr ⟨a,mul_le_mul_of_nonneg_left b wp.le⟩
  have test := boxes e e' x v (W*u) (W*z) hx hX vp.1 vp.2.1 (mul_nonneg wp.le hu)
    (mul_nonneg wp.le hz) (by linarith) ord
  dsimp only at test
  rw [affine,normU,normZ,vp.2.2,add] at test
  obtain ⟨t,t',t0,t1,s0,s1,accepted⟩ := test tube tail origin
  have scalar (b b' : Bool) :
      tangent e b u z 1 t τ a P y+tangent e' b' z u 1 t' τ a P y ≤
      2*(9+2*P*w^2)+(multiplier e u*(z^2-1)+multiplier e' z*(u^2-1)) := by
    have val := accepted b b'
    change tangent e b (W*u) (W*z) W t τ a P y+tangent e' b' (W*z) (W*u) W t' τ a P y ≤ _ at val
    rw [scale_tangent,scale_tangent] at val
    change _ ≤ 2*(9+2*P*w^2)*W^2+multiplier e u*((W*z)^2-W^2)+multiplier e' z*((W*u)^2-W^2) at val
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos wp)
    nlinarith only [val]
  obtain ⟨_,_,jp,jhi⟩ := envelopes x hx
  have tp : 0 ≤ τ := by dsimp [τ]; positivity
  have tt : τ ≤ 2/3 := by dsimp [τ]; linarith
  have ex := tangent_max e u z q t τ a P y hu hz tp tt hq hQ (by exact_mod_cast t0) (by exact_mod_cast t1)
  have ey := tangent_max e' z u p t' τ a P y hz hu tp tt hp hP (by exact_mod_cast s0) (by exact_mod_cast s1)
  change relaxed e u z q τ a P y+relaxed e' z u p τ a P y ≤ _
  refine (add_le_add ex ey).trans ?_
  rcases max_choice (tangent e false u z 1 t τ a P y) (tangent e true u z 1 t τ a P y) with aa | aa <;>
    rcases max_choice (tangent e' false z u 1 t' τ a P y) (tangent e' true z u 1 t' τ a P y) with bb | bb <;>
    rw [aa,bb] <;> first | exact scalar false false | exact scalar false true | exact scalar true false | exact scalar true true

/-- The outstanding compact boxes suffice for every finite pair, every
action in [0,1], and every ordered or reversed type pair. -/
theorem certificate_of_remaining (boxes : remaining) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hY : y ≤ 1) :
    pairCertificate (21/25*slope x) (1+8*value x+2*(4*slope x)*(y-x)) (4*slope x) y
      (9+2*(4*slope x)*(y-x)^2) multiplier := by
  intro u z q p e e' hu hz hq hQ hp hP
  by_cases h : ordered e e' u z
  · exact checked_ordered boxes e e' x y u z q p hx hxy hY hu hz hq hQ hp hP h
  · have rev : ordered e' e z u := by
      cases e <;> cases e' <;> simp [ordered] at * <;> linarith
    have rr := checked_ordered boxes e' e x y z u p q hx hxy hY hz hu hp hP hq hQ rev
    dsimp only at rr
    linarith only [rr]

/-- The outstanding boxes imply the actual finite-client comparison at
the exponential clock, including later rounds with y below x. -/
theorem finite_comparison_of_remaining {ι : Type*} [Fintype ι] (boxes : remaining)
    (π u R s : ι → ℝ) (q : ι → ι → ℝ) (x y : ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hone : ∑ i, π i = 1) (hunit : avg π (fun i => (u i)^2) = 1)
    (hu : ∀ i, 0 ≤ u i) (hR : ∀ i, 0 ≤ R i) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hq : ∀ i t, 0 ≤ q i t ∧ q i t ≤ 1) (hx : 0 ≤ x) (hX : x ≤ 1)
    (hy : 0 < y) (hY : y ≤ 1)
    (hrad : ∀ i t, q i t < 1 → R i*(1-(21/25*slope x)*q i t) ≤ u i+u t) :
    let τ := 21/25*slope x
    let P := 4*slope x
    let a := 1+8*value x+2*P*(y-x)
    avg π (fun i => rowValue (u i) (R i) τ a P y (s i) (avg π (q i))
      (avg π (fun t => (1-q i t)*max 0 ((u t)^2-a*(u i)^2)))) ≤ 9+2*P*(y-x)^2/y := by
  obtain ⟨_,_,hS,hB⟩ := envelopes x hx
  exact finite_comparison π u R s q _ _ _ x y hπ hone hunit hu hR hs hq
    (by linarith) (by linarith) hX hy hY hrad fun v hv hV =>
      ⟨multiplier, certificate_of_remaining boxes x v hx hv hV⟩

#print axioms finite_comparison_of_remaining
#print axioms certificate_of_remaining
end
end KMeansKernel
