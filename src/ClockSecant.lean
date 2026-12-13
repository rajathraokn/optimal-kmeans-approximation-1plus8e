import Centered

namespace KMeansCentered
open MeasureTheory KMeansClock KMeansBox
open scoped BigOperators

/-- The tangent-line inequality for exp, with a different prefactor at each
endpoint, bounds the integral's secant without differentiating an integral. -/
private theorem moment_tangent (k : ℕ) (u v : ℝ) :
    -(u-v)*moment (k+1) v ≤ moment k u-moment k v := by
  let f := fun x t : ℝ => t^k * Real.exp (-(x*t))
  let g := fun t : ℝ => -(u-v)*(t^(k+1)*Real.exp (-(v*t)))
  have cf (x : ℝ) : Continuous (f x) := by dsimp [f]; fun_prop
  have cg : Continuous g := by dsimp [g]; fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1)
    (by norm_num) (cg.intervalIntegrable _ _)
    (((cf u).sub (cf v)).intervalIntegrable _ _) (fun t ht => by
      have expBound := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(u-v)*t))
        (Real.exp_pos (-(v*t))).le
      rw [← Real.exp_add,show -(u-v)*t+ -(v*t) = -(u*t) by ring] at expBound
      have bound := mul_le_mul_of_nonneg_left expBound (pow_nonneg ht.1 k)
      dsimp [f,g]
      rw [pow_succ]
      nlinarith only [bound])
  dsimp [g] at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((cf u).intervalIntegrable _ _) ((cf v).intervalIntegrable _ _)] at h
  exact h

def momentSlope (k : ℕ) (B : Box) : Box := 0-Box.momentBox (k+1) B

theorem moment_secant (k : ℕ) (B : Box) {u v : ℝ} (hu : B.holds u) (hv : B.holds v)
    (hl : 0 ≤ B.lo) (hh : B.hi ≤ 1) :
    ∃ k' : ℝ, (momentSlope k B).holds k' ∧ moment k u - moment k v = k'*(u-v) := by
  let S := Box.momentBox (k+1) B
  have z : (0:Box).holds (0:ℝ) := by change ((0:ℚ):ℝ) ≤ 0 ∧ (0:ℝ) ≤ (0:ℚ); norm_num
  have mem {x : ℝ} (hx : B.holds x) : (momentSlope k B).holds (-moment (k+1) x) := by
    have h := Box.sub_holds z (Box.moment_holds (k+1) hx hl hh)
    simp only [zero_sub] at h; exact h
  have increase (u v : ℝ) (hu : B.holds u) (hv : B.holds v) (d : v < u) :
      ∃ s : ℝ, (momentSlope k B).holds s ∧ moment k u-moment k v=s*(u-v) := by
    have d0 := sub_pos.mpr d
    refine ⟨(moment k u-moment k v)/(u-v),⟨?_,?_⟩,by field_simp⟩
    · refine (mem hv).1.trans ((le_div_iff₀ d0).2 ?_)
      linarith only [moment_tangent k u v]
    · refine ((div_le_iff₀ d0).2 ?_).trans (mem hu).2
      linarith only [moment_tangent k v u]
  rcases lt_trichotomy u v with lt | eq | gt
  · obtain ⟨s,hs,d⟩ := increase v u hv hu lt
    exact ⟨s,hs,by linarith⟩
  · subst v; exact ⟨_,mem hu,by simp⟩
  · exact increase u v hu hv gt

def momentJet (k : ℕ) (A : Jet) : Jet :=
  ⟨Box.momentBox k A.val,fun i => momentSlope k A.val*A.d i⟩

theorem moment_sound {A : Jet} {h : Fin 4 → ℝ} {a c : ℝ} (k : ℕ) (ha : A.Holds h a c)
    (hl : 0 ≤ A.val.lo) (hh : A.val.hi ≤ 1) :
    (momentJet k A).Holds h (moment k a) (moment k c) := by
  obtain ⟨q,hq,eq⟩ := moment_secant k A.val ha.1 ha.2.1 hl hh
  exact compose_sound (F:=moment k) ha (Box.moment_holds k ha.1 hl hh)
    (Box.moment_holds k ha.2.1 hl hh) hq eq

#print axioms moment_sound
end KMeansCentered
