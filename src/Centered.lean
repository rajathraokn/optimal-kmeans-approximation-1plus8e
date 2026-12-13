import KernelBoxInput

/-! A centered enclosure proved with finite differences. For any two points in
a four-dimensional box the difference of the function values has a linear
representation in their displacement, with one coefficient per coordinate in
the indicated interval. This invariant also applies at nonsmooth points. -/
namespace KMeansCentered
open KMeansBox
open scoped BigOperators

structure Jet where
  val : Box
  d : Fin 4 → Box

def Jet.Holds (j : Jet) (h : Fin 4 → ℝ) (x c : ℝ) : Prop :=
  j.val.holds x ∧ j.val.holds c ∧
  ∃ g : Fin 4 → ℝ, (∀ i, (j.d i).holds (g i)) ∧ x-c = ∑ i, g i*h i

def const (B : Box) : Jet := ⟨B,fun _ => 0⟩
def var (B : Box) (axis : Fin 4) : Jet := ⟨B,fun i => if i=axis then 1 else 0⟩
def add (A B : Jet) : Jet := ⟨A.val+B.val,fun i => A.d i + B.d i⟩
def sub (A B : Jet) : Jet := ⟨A.val-B.val,fun i => A.d i - B.d i⟩
def mul (A B : Jet) : Jet := ⟨A.val*B.val, fun i => A.d i*B.val+A.val*B.d i⟩

private theorem zero_mem : (0:Box).holds (0:ℝ) := by
  change ((0:ℚ):ℝ) ≤ 0 ∧ (0:ℝ) ≤ (0:ℚ)
  norm_num
private theorem one_mem : (1:Box).holds (1:ℝ) := by
  change ((1:ℚ):ℝ) ≤ 1 ∧ (1:ℝ) ≤ (1:ℚ)
  norm_num

theorem const_sound {B : Box} {x : ℝ} (hb : B.holds x) (h : Fin 4 → ℝ) :
    (const B).Holds h x x :=
  ⟨hb,hb,fun _ => 0,fun _ => zero_mem,by simp⟩

theorem var_sound (B : Box) (j : Fin 4) (x c : Fin 4 → ℝ)
    (hx : B.holds (x j)) (hc : B.holds (c j)) :
    (var B j).Holds (fun i => x i-c i) (x j) (c j) := by
  refine ⟨hx,hc,fun i => if i=j then 1 else 0,?_,?_⟩
  · intro i
    by_cases eq : i=j <;> simp only [var,eq,ite_true,ite_false] <;> first | exact one_mem | exact zero_mem
  · simp [ite_mul]

variable {A B : Jet} {h : Fin 4 → ℝ} {a ac b bc : ℝ}

theorem add_sound (ha : A.Holds h a ac) (hb : B.Holds h b bc) :
    (add A B).Holds h (a+b) (ac+bc) := by
  obtain ⟨al,ar,g,hg,eg⟩ := ha
  obtain ⟨bl,br,f,hf,ef⟩ := hb
  refine ⟨Box.add_holds al bl,Box.add_holds ar br,fun i => g i + f i,
    fun i => Box.add_holds (hg i) (hf i),?_⟩
  simp_rw [add_mul,Finset.sum_add_distrib,← eg,← ef]
  ring

theorem sub_sound (ha : A.Holds h a ac) (hb : B.Holds h b bc) :
    (sub A B).Holds h (a-b) (ac-bc) := by
  obtain ⟨al,ar,g,hg,eg⟩ := ha
  obtain ⟨bl,br,f,hf,ef⟩ := hb
  refine ⟨Box.sub_holds al bl,Box.sub_holds ar br,fun i => g i - f i,
    fun i => Box.sub_holds (hg i) (hf i),?_⟩
  simp_rw [sub_mul,Finset.sum_sub_distrib,← eg,← ef]
  ring

theorem mul_sound (ha : A.Holds h a ac) (hb : B.Holds h b bc) :
    (mul A B).Holds h (a*b) (ac*bc) := by
  obtain ⟨al,ar,g,hg,eg⟩ := ha
  obtain ⟨bl,br,f,hf,ef⟩ := hb
  refine ⟨Box.mul_holds al bl,Box.mul_holds ar br,fun i => g i * bc + a*f i,
    fun i => Box.add_holds (Box.mul_holds (hg i) br) (Box.mul_holds al (hf i)),?_⟩
  simp_rw [show ∀ i, (g i*bc+a*f i)*h i = bc*(g i*h i)+a*(f i*h i) by intro i; ring,
    Finset.sum_add_distrib,← Finset.mul_sum,← eg,← ef]
  ring

/-- Compose with a function whose secant between the two particular inputs
is enclosed. The secant can be chosen freely when the inputs agree. -/
theorem compose_sound {V S : Box} {F : ℝ → ℝ} {k : ℝ}
    (ha : A.Holds h a ac) (hv : V.holds (F a)) (hc : V.holds (F ac))
    (hk : S.holds k) (hd : F a-F ac=k*(a-ac)) :
    (Jet.mk V (fun i => S*A.d i)).Holds h (F a) (F ac) := by
  obtain ⟨_,_,g,hg,eg⟩ := ha
  refine ⟨hv,hc,fun i => k*g i,fun i => Box.mul_holds hk (hg i),?_⟩
  simp_rw [mul_assoc, ← Finset.mul_sum,← eg,hd]

def posSlope (B : Box) : Box := if B.hi ≤ 0 then 0 else if 0 ≤ B.lo then 1 else ⟨0,1⟩
def pos (A : Jet) : Jet := ⟨A.val.posPart,fun i => posSlope A.val*A.d i⟩

private theorem secant_pos (B : Box) {u v : ℝ} (hu : B.holds u) (hv : B.holds v) :
    ∃ k, (posSlope B).holds k ∧ max 0 u-max 0 v = k*(u-v) := by
  unfold posSlope
  by_cases neg : B.hi ≤ 0
  · rw [ite_eq_left neg]
    have h : (B.hi:ℝ) ≤ 0 := by exact_mod_cast neg
    exact ⟨0,zero_mem,by rw [max_eq_left (hu.2.trans h),max_eq_left (hv.2.trans h)]; ring⟩
  rw [ite_eq_right neg]
  by_cases positive : 0 ≤ B.lo
  · rw [ite_eq_left positive]
    have h : (0:ℝ) ≤ B.lo := by exact_mod_cast positive
    exact ⟨1,one_mem,by rw [max_eq_right (h.trans hu.1),max_eq_right (h.trans hv.1)]; ring⟩
  rw [ite_eq_right positive]
  have z : (Box.mk 0 1).holds (0:ℝ) := by norm_num [Box.holds]
  have o : (Box.mk 0 1).holds (1:ℝ) := by norm_num [Box.holds]
  have cross (u v : ℝ) (u0 : 0 < u) (v0 : v ≤ 0) :
      ∃ k, (Box.mk 0 1).holds k ∧ u=k*(u-v) := by
    have d : 0 < u-v := by linarith
    refine ⟨u/(u-v),?_,by field_simp⟩
    simp only [Box.holds,Rat.cast_zero,Rat.cast_one]
    exact ⟨div_nonneg u0.le d.le,(div_le_one d).mpr (by linarith)⟩
  by_cases up : u ≤ 0
  · rw [max_eq_left up]
    by_cases vp : v ≤ 0
    · exact ⟨0,z,by rw [max_eq_left vp]; ring⟩
    · obtain ⟨k,hk,hv'⟩ := cross v u (lt_of_not_ge vp) up
      exact ⟨k,hk,by rw [max_eq_right (le_of_not_ge vp)]; linarith⟩
  · rw [max_eq_right (le_of_not_ge up)]
    by_cases vp : v ≤ 0
    · obtain ⟨k,hk,hu'⟩ := cross u v (lt_of_not_ge up) vp
      exact ⟨k,hk,by rwa [max_eq_left vp,sub_zero]⟩
    · exact ⟨1,o,by rw [max_eq_right (le_of_not_ge vp)]; ring⟩

theorem pos_sound (ha : A.Holds h a ac) :
    (pos A).Holds h (max 0 a) (max 0 ac) := by
  obtain ⟨k,hk,hd⟩ := secant_pos A.val ha.1 ha.2.1
  exact compose_sound (F:=max 0) ha (Box.posPart_holds ha.1)
    (Box.posPart_holds ha.2.1) hk hd

def inv (A : Jet) : Jet :=
  let v := A.val.invHalf
  ⟨v,fun i => (0-v*v)*A.d i⟩

theorem inv_sound (ha : A.Holds h a ac) (hlo : 1/2 ≤ a) (hlo' : 1/2 ≤ ac) :
    (inv A).Holds h (1/a) (1/ac) := by
  have p := Box.invHalf_holds ha.1 hlo
  have q := Box.invHalf_holds ha.2.1 hlo'
  apply compose_sound (F := fun u => 1/u) ha p q (Box.sub_holds zero_mem (Box.mul_holds p q))
  field_simp [(by linarith : a ≠ 0),(by linarith : ac ≠ 0)]
  ring

def mag (s : Box) : ℚ := max (-s.lo) s.hi

theorem centered_upper {j : Jet} {x c : ℝ} {h : Fin 4 → ℝ} (hj : j.Holds h x c)
    (upper : ℚ) (hc : c ≤ upper) (r : Fin 4 → ℚ) (hr : ∀ i, |h i| ≤ r i) :
    x ≤ ((upper + ∑ i, mag (j.d i)*r i : ℚ):ℝ) := by
  obtain ⟨_,_,g,hg,eq⟩ := hj
  have hs : ∀ i, |g i| ≤ (mag (j.d i) : ℝ) := by
    intro i
    simp only [mag,Rat.cast_max,Rat.cast_neg,abs_le]
    constructor
    · have lo := hg i |>.1
      linarith only [lo,le_max_left (-(j.d i).lo:ℝ) ((j.d i).hi:ℝ)]
    · exact (hg i).2.trans (le_max_right _ _)
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (le_abs_self (g i*h i)).trans ((abs_mul (g i) (h i)).le.trans
      (mul_le_mul (hs i) (hr i) (abs_nonneg _) ((abs_nonneg _).trans (hs i)))))
  push_cast
  linarith only [eq,he,hc]

#print axioms centered_upper
end KMeansCentered
