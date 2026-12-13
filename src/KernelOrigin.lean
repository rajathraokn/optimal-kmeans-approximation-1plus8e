import KernelTail

/-! Uniform analytic proof of the symmetric kernel inequality on the
small-radius square for every time, action and orientation. -/
namespace KMeansOrigin
open KMeansFCI KMeansClock KMeansFrozen
noncomputable section

private theorem slope_line (x : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1) :
    4*slope x ≤ 2-3*x/4 := by
  obtain ⟨_,hi,_,_⟩ := envelopes x hx
  have powBound (n : ℕ) : x^(n+1) ≤ x := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hx hX : x^n ≤ 1) hx
  unfold slopeHi at hi
  have h2 : x^2 ≤ x := powBound 1
  have h4 : x^4 ≤ x := powBound 3
  have h6 : x^6 ≤ x := powBound 5
  linarith only [hi,h2,h4,h6,
    pow_nonneg hx 3,pow_nonneg hx 5,hx]

private theorem small_row (e : Bool) (u z q τ a P y : ℝ)
    (hu : 0 ≤ u) (hU : u ≤ 1/16) (hz : 0 ≤ z) (hZ : z ≤ 1/16)
    (hq : 0 ≤ q) (hQ : q ≤ 1) (ht : 0 ≤ τ) (hT : τ ≤ 1/2)
    (ha : a ≤ 5) (hP : 0 ≤ P) (hP' : P ≤ 2) (hy : 0 ≤ y) (hY : y ≤ 1) :
    relaxed e u z q τ a P y ≤ 27/256+P*(1+y) := by
  let R := (u+z)/(1-τ*q)
  let α : ℝ := if e then 1-τ else 1
  have tq := mul_le_mul_of_nonneg_left hQ ht
  have d : 0 < 1-τ*q := by linarith
  have hr : 0 ≤ R := div_nonneg (add_nonneg hu hz) d.le
  have hR : R ≤ 1/4 := (div_le_iff₀ d).mpr (by linarith)
  have hc : 0 ≤ α ∧ α ≤ 1 := by cases e <;> dsimp [α] <;> constructor <;> linarith
  have b := mul_le_mul_of_nonneg_right hc.2 hr
  have ba : 0 ≤ u+α*R := add_nonneg hu (mul_nonneg hc.1 hr)
  have sq := pow_le_pow_left₀ ba (by linarith only [b,hR,hU] : u+α*R ≤ 5/16) 2
  have U := pow_le_pow_left₀ hu hU 2
  have au : a*u^2 ≤ 25/256 := by nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg u),U]
  have s1 := mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr hQ)
  have s2 := mul_le_mul_of_nonneg_left au hq
  have pen := mul_nonneg (sub_nonneg.mpr hQ) (le_max_left 0 (z^2-a*u^2))
  have yq := mul_le_mul_of_nonneg_left hQ hy
  have yp : 0 ≤ P*(1-y*q) := mul_nonneg hP (by linarith)
  have yP : P*(1-y*q) ≤ 2 := by nlinarith only [mul_nonneg hP (mul_nonneg hy hq),hP']
  have bonus := mul_le_mul yP U (sq_nonneg u) (by norm_num : (0:ℝ) ≤ 2)
  have pbound := mul_le_mul_of_nonneg_left yq hP
  have two : P*y ≤ P := by simpa using mul_le_mul_of_nonneg_left hY hP
  change (1-q)*(u+α*R)^2+q*(a*u^2+2*P*y)+(if e then P*(1-y*q)*(1+u^2) else 0)
     -(1-q)*max 0 (z^2-a*u^2) ≤ _
  cases e <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    nlinarith only [s1,s2,pen,bonus,pbound,two]

/-- Every oriented row pair, including at the origin, for normalized radii
in [0,1/16]. The two times range over the full comparison triangle. -/
theorem all_types_at_origin (e e' : Bool) (x y u z q p : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hY : y ≤ 1)
    (hu : 0 ≤ u) (hU : u ≤ 1/16) (hz : 0 ≤ z) (hZ : z ≤ 1/16)
    (hq : 0 ≤ q) (hQ : q ≤ 1) (hp : 0 ≤ p) (hP : p ≤ 1) :
    let τ := 21/25*slope x
    let P := 4*slope x
    let a := 1+8*value x+8*slope x*(y-x)
    relaxed e u z q τ a P y+relaxed e' z u p τ a P y ≤
      2*(9+2*P*(y-x)^2)+(multiplier e u*(z^2-1)+multiplier e' z*(u^2-1)) := by
  let P := 4*slope x
  let τ := 21/25*slope x
  let a := 1+8*value x+8*slope x*(y-x)
  obtain ⟨_,_,J,Jhi⟩ := envelopes x hx
  have pl : 0 ≤ P := by dsimp [P]; positivity
  have ps : P ≤ 2-3*x/4 := slope_line x hx (hxy.trans hY)
  have ha : a ≤ 5 := by dsimp [a]; nlinarith only [KMeansTail.linear_clock_bound x,
    mul_le_mul_of_nonneg_right Jhi (sub_nonneg.mpr hxy),hY]
  have row b u' z' q' h1 h2 h3 h4 h5 h6 := small_row b u' z' q' τ a P y
    h1 h2 h3 h4 h5 h6 (by dsimp [τ]; positivity) (by dsimp [τ]; linarith)
    ha pl (by dsimp [P]; linarith) (hx.trans hxy) hY
  have ur := row e u z q hu hU hz hZ hq hQ
  have zr := row e' z u p hz hZ hu hU hp hP
  obtain ⟨uf,uF⟩ := origin_bounds e u hu hU
  obtain ⟨zf,zF⟩ := origin_bounds e' z hz hZ
  have shape : 1+y-2*(y-x)^2 ≤ 9/8+x := by nlinarith only [sq_nonneg (y-x-1/4)]
  have clock := mul_le_mul_of_nonneg_left shape pl
  have line := mul_le_mul_of_nonneg_right ps (by linarith : 0 ≤ 9/8+x)
  change relaxed e u z q τ a P y+relaxed e' z u p τ a P y ≤ _
  change _ ≤ 2*(9+2*P*(y-x)^2)+(multiplier e u*(z^2-1)+multiplier e' z*(u^2-1))
  nlinarith only [ur,zr,clock,line,sq_nonneg (x-37/48),uF,zF,
    mul_nonneg uf (sq_nonneg z),mul_nonneg zf (sq_nonneg u)]

#print axioms all_types_at_origin
end
end KMeansOrigin
