import FrozenMultiplier
import TailMajorant

/-! All kernel type pairs for u,z ≥ 10 (the two constant multiplier tails).
This includes unbounded radii, arbitrary actions and the entire clock range.
The estimates do not require numerical boxes at the homogeneous boundary. -/
namespace KMeansTail
open KMeansFCI KMeansFrozen KMeansClock MeasureTheory
noncomputable section

theorem linear_clock_bound (x : ℝ) : value x ≤ x/2 := by
  have cmp : value x ≤ ∫ t in (0:ℝ)..1, x*t := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by fun_prop : Continuous (fun t : ℝ => 1-Real.exp (-(x*t)))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun t : ℝ => x*t)).intervalIntegrable _ _
    · intro t _; linarith only [Real.add_one_le_exp (-(x*t))]
  rw [intervalIntegral.integral_const_mul,integral_id] at cmp
  linarith

private theorem row_bounds (u z q τ a P y : ℝ) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hq : 0 ≤ q) (hQ : q ≤ 1) (ht : 0 ≤ τ) (hT : τ ≤ 21/50)
    (ha : a ≤ 5) (hP : 0 ≤ P) (hP' : P ≤ 2) (hy : 0 ≤ y) (hY : y ≤ 1) :
    relaxed false u z q τ a P y ≤ majorant q u z+4 ∧
    relaxed false u z q τ a P y ≤ 13*u^2+2*z^2+4 ∧
    relaxed true u z q τ a P y ≤ 7*u^2+5*z^2+6 := by
  let d := 1-τ*q
  have tt : τ*q ≤ (21/50)*q := mul_le_mul_of_nonneg_right hT hq
  have dpos : 0 < d := by dsimp [d]; linarith
  have dsmall : d ≤ 1 := by dsimp [d]; linarith only [mul_nonneg ht hq]
  have pay : q*(2*P*y) ≤ 4 := by
    have py := mul_le_mul hP' hY hy (by norm_num : (0:ℝ) ≤ 2)
    have h := mul_le_mul_of_nonneg_left py hq
    linarith only [h,hQ]
  have fee := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (sq_nonneg u)) hq
  have pen := mul_nonneg (sub_nonneg.mpr hQ) (le_max_left 0 (z^2-a*u^2))
  have plain : relaxed false u z q τ a P y ≤ (1-q)*(u+(u+z)/d)^2+5*q*u^2+4 := by
    simp only [relaxed,endpoint,Bool.false_eq_true,if_false,one_mul,add_zero]
    dsimp only [d]; nlinarith only [pay,fee,pen]
  have comparison : (u+z)/d ≤ (u+z)/(1-21/50*q) :=
    div_le_div_of_nonneg_left (add_nonneg hu hz) (by linarith) (by dsimp [d]; linarith)
  have changeDen := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg hu (div_nonneg (add_nonneg hu hz) dpos.le)) (add_le_add_right comparison u) 2)
    (sub_nonneg.mpr hQ)
  refine ⟨plain.trans (by unfold majorant; linarith only [changeDen]),?_,?_⟩
  · have denLower : 1-q ≤ d^2 := by
      dsimp [d]; nlinarith only [tt,hq,sq_nonneg (τ*q)]
    have coef := (div_le_one (sq_pos_of_pos dpos)).mpr denLower
    have small : u*d+u+z ≤ 2*u+z := by nlinarith only [mul_le_mul_of_nonneg_left dsmall hu]
    have square := pow_le_pow_left₀ (by positivity : 0 ≤ u*d+u+z) small 2
    have prod := mul_le_mul_of_nonneg_right coef (sq_nonneg (u*d+u+z))
    have geom : (1-q)*(u+(u+z)/d)^2 = (1-q)/d^2*(u*d+u+z)^2 := by
      field_simp [dpos.ne']; ring
    rw [geom] at plain
    have direct : (1-q)/d^2*(u*d+u+z)^2 ≤ (2*u+z)^2 := prod.trans (by simpa using square)
    refine plain.trans (add_le_add_left (add_le_add direct (show 5*q*u^2 ≤ 5*u^2 by
      nlinarith only [mul_le_mul_of_nonneg_right hQ (sq_nonneg u)])) 4 |>.trans ?_)
    nlinarith only [sq_nonneg (2*u-z)]
  · have hfac : 1-τ ≤ d := by dsimp [d]; nlinarith only [mul_le_mul_of_nonneg_left hQ ht]
    have base : (1-τ)*((u+z)/d) ≤ u+z := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ dpos).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hfac (add_nonneg hu hz)])
    have h0 : 0 ≤ u+(1-τ)*((u+z)/d) := by
      apply add_nonneg hu (mul_nonneg (by linarith) (div_nonneg (add_nonneg hu hz) dpos.le))
    have sq := pow_le_pow_left₀ h0 (by linarith only [base] : u+(1-τ)*((u+z)/d) ≤ 2*u+z) 2
    have step := mul_le_mul_of_nonneg_left (sq.trans (by nlinarith only [sq_nonneg (u-2*z)] :
      (2*u+z)^2 ≤ 5*(u^2+z^2))) (sub_nonneg.mpr hQ)
    have ep := mul_le_mul_of_nonneg_left (show 1-y*q ≤ 1 by linarith only [mul_nonneg hy hq]) hP
    have bonus := mul_le_mul_of_nonneg_right (ep.trans (show P*1 ≤ 2 by linarith)) (by positivity : 0 ≤ 1+u^2)
    simp only [relaxed,endpoint,if_true]
    dsimp only [d] at step
    nlinarith only [step,fee,pay,pen,bonus,mul_nonneg hq (sq_nonneg z)]

/-- The actual pointwise hypothesis in (5) with the full frozen multipliers
on the entire region where both normalized radii are at least ten. -/
theorem all_types_on_tail (e e' : Bool) (x y u z q p : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hY : y ≤ 1) (hu : 10 ≤ u) (hz : 10 ≤ z)
    (hq : 0 ≤ q) (hQ : q ≤ 1) (hp : 0 ≤ p) (hP : p ≤ 1) :
    let τ := 21/25*slope x
    let P := 4*slope x
    let a := 1+8*value x+8*slope x*(y-x)
    relaxed e u z q τ a P y+relaxed e' z u p τ a P y ≤
      2*(9+2*P*(y-x)^2)+(multiplier e u*(z^2-1)+multiplier e' z*(u^2-1)) := by
  obtain ⟨_,_,J,Jhi⟩ := envelopes x hx
  let τ := 21/25*slope x
  let P := 4*slope x
  let a := 1+8*value x+8*slope x*(y-x)
  have ha : a ≤ 5 := by dsimp [a]; nlinarith only [linear_clock_bound x,
    mul_le_mul_of_nonneg_right Jhi (sub_nonneg.mpr hxy),hY]
  have rows r s (hr : 10 ≤ r) (hs : 10 ≤ s) v (hv : 0 ≤ v) (hv' : v ≤ 1) :=
    row_bounds r s v τ a P y (by linarith) (by linarith) hv hv' (by dsimp [τ]; positivity)
      (by dsimp [τ]; linarith) ha (by dsimp [P]; positivity) (by dsimp [P]; linarith) (hx.trans hxy) hY
  obtain ⟨u0,u0',u1⟩ := rows u z hu hz q hq hQ
  obtain ⟨z0,z0',z1⟩ := rows z u hz hu p hp hP
  obtain ⟨h0,_,h1,_⟩ := tail_bounds
  have U : 100 ≤ u^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ u+10)]
  have Z : 100 ≤ z^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (by linarith : 0 ≤ z+10)]
  have uf := mul_le_mul_of_nonneg_right h0 (show 0 ≤ u^2-1 by linarith)
  have zf := mul_le_mul_of_nonneg_right h0 (show 0 ≤ z^2-1 by linarith)
  have ut := mul_le_mul_of_nonneg_right h1 (show 0 ≤ u^2-1 by linarith)
  have zt := mul_le_mul_of_nonneg_right h1 (show 0 ≤ z^2-1 by linarith)
  have bonus : 0 ≤ P*(y-x)^2 := mul_nonneg (by dsimp [P]; positivity) (sq_nonneg _)
  change relaxed e u z q τ a P y+relaxed e' z u p τ a P y ≤ _
  rw [on_tail e u hu,on_tail e' z hz]
  change _ ≤ 2*(9+2*P*(y-x)^2)+(tail e*(z^2-1)+tail e'*(u^2-1))
  have pairBound := majorant_pair q p u z hq hQ hp hP
  cases e <;> cases e' <;> nlinarith only [uf,zf,ut,zt,U,Z,bonus,u0,z0,pairBound,u0',z0',u1,z1]

#print axioms all_types_on_tail
end
end KMeansTail
