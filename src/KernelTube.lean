import FiniteComparison

/-! The (0,0) equality region of the c = 8 kernel certificate. The six
central knot coordinates below are the exact dyadic values of entries
6, 7, 8 and 26, 27, 28 (zero-based) of fci2_certificate/cp2r.npy.
The derivative test on the full outer tube is a separate premise. -/
namespace KMeansTube
open KMeansFCI
noncomputable section

def xL : ℝ := 8106479329266893 / 9007199254740992
def xR : ℝ := 2476979795053773 / 2251799813685248
def fL : ℝ := 2476979795053773 / 281474976710656
def fR : ℝ := 2589569785738035 / 281474976710656
def leftSlope : ℝ := (9-fL)/(1-xL)
def rightSlope : ℝ := (fR-9)/(xR-1)
def slope (u : ℝ) : ℝ := if u ≤ 1 then leftSlope else rightSlope
def f0 (u : ℝ) : ℝ := 9 + slope u*(u-1)

/-- The two affine pieces interpolate the original three dyadic knots and
span the outer tube. The error in either slope is at most 4·10⁻¹². -/
theorem dyadic_tube_data :
    xL < 969/1000 ∧ 1031/1000 < xR ∧
    f0 xL = fL ∧ f0 1 = 9 ∧ f0 xR = fR ∧
    |leftSlope-2| ≤ 4/10^12 ∧ |rightSlope-2| ≤ 4/10^12 := by
  norm_num [xL, xR, f0, slope, leftSlope, rightSlope, fL, fR, abs_of_nonpos, abs_of_nonneg]

private theorem slope_close (t : ℝ) : |slope t-2| ≤ 1/1000 := by
  obtain ⟨_, _, _, _, _, hl, hr⟩ := dyadic_tube_data
  unfold slope
  split <;> linarith

private theorem cross_bound (a b : ℝ) : |a*b| ≤ (a^2+b^2)/2 := by
  apply abs_le.mpr
  constructor
  · linarith only [sq_nonneg (a+b)]
  · linarith only [sq_nonneg (a-b)]

private theorem gain_bound (a b k : ℝ) (h : -(a*b*k) ≤ (a^2+b^2)/10) :
    0 ≤ 4*(a^2+b^2)+a*b*k := by
  linarith only [h, sq_nonneg a, sq_nonneg b]

/-- At q = q' = 0 the exact squared kernel already obeys (5) throughout
the tube, uniformly in the model coefficient a. -/
theorem zero_pair (u z τ a P x y : ℝ) (hu : |u-1| ≤ 31/1000)
    (hz : |z-1| ≤ 31/1000) (hP : 0 ≤ P) :
    relaxed false u z 0 τ a P y + relaxed false z u 0 τ a P y ≤
      2*(9+2*P*(y-x)^2) + (f0 u*(z^2-1)+f0 z*(u^2-1)) := by
  let α := u-1
  let β := z-1
  let K := 2*(α+β)+(slope u-2)*(2+β)+(slope z-2)*(2+α)
  have hα : |α| ≤ 31/1000 := hu
  have hβ : |β| ≤ 31/1000 := hz
  have hsum : |α+β| ≤ 62/1000 := by linarith only [abs_add_le α β, hα, hβ]
  have hshift (v : ℝ) (h : |v| ≤ 31/1000) : |2+v| ≤ 3 := by
    have hh := abs_add_le (2:ℝ) v
    norm_num at hh
    linarith
  have err (w v : ℝ) (h : |v| ≤ 31/1000) : |(slope w-2)*(2+v)| ≤ 3/1000 := by
    rw [abs_mul]
    have hh := mul_le_mul (slope_close w) (hshift v h) (abs_nonneg _) (by norm_num)
    linarith
  have hK : |K| ≤ 1/5 := by
    have hh := abs_add_le (2*(α+β)+(slope u-2)*(2+β)) ((slope z-2)*(2+α))
    have hj := abs_add_le (2*(α+β)) ((slope u-2)*(2+β))
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hj
    dsimp [K]
    linarith only [hh, hj, hsum, err u β hβ, err z α hα]
  have cross := cross_bound α β
  have control : -(α*β*K) ≤ (α^2+β^2)/10 := by
    calc
      _ ≤ |α*β*K| := neg_le_abs _
      _ = abs (α*β) * abs K := abs_mul _ _
      _ ≤ ((α^2+β^2)/2)*(1/5) :=
        mul_le_mul cross hK (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have gain := gain_bound α β K control
  have identity : 18+(f0 u*(z^2-1)+f0 z*(u^2-1))-((2*u+z)^2+(2*z+u)^2) =
      4*(α^2+β^2)+α*β*K := by dsimp [α,β,K,f0]; ring
  have he (v w : ℝ) : relaxed false v w 0 τ a P y ≤ (2*v+w)^2 := by
    simp [relaxed, endpoint]
    nlinarith only [le_max_left 0 (w^2-a*v^2)]
  nlinarith only [he u z, he z u, identity, gain, mul_nonneg hP (sq_nonneg (y-x))]

/-- The derivative exactly as tested by localcheck.py. -/
def derivativeAtZero (u z τ a P y : ℝ) : ℝ :=
  2*τ*(2*u+z)*(u+z)-(2*u+z)^2+a*u^2+2*P*y+max 0 (z^2-a*u^2)

private theorem maximized_at_zero (u z q τ a P y : ℝ) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 2/3) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hd : derivativeAtZero u z τ a P y ≤ 0) :
    relaxed false u z q τ a P y ≤ relaxed false u z 0 τ a P y := by
  have ht := relaxed_tangent_bound false u z q 0 τ a P y hu hz hτ hτ1 hq hq1
    (by norm_num) (by norm_num)
  simp only [Bool.false_eq_true, if_false, zero_mul, mul_zero, one_mul, mul_one, sub_zero,
    sub_self, one_pow, div_one, zero_add, add_zero] at ht
  apply ht.trans
  apply max_le le_rfl
  unfold derivativeAtZero at hd
  linarith only [hd]

/-- The full (0,0) ordered-pair certificate in the tube follows from the
local derivative tests in both orientations. Equality at u=z=1 is allowed. -/
theorem tube_pair_certificate (u z q q' τ a P x y : ℝ)
    (hu : |u-1| ≤ 31/1000) (hz : |z-1| ≤ 31/1000) (hP : 0 ≤ P)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 2/3) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hq' : 0 ≤ q') (hq'1 : q' ≤ 1)
    (hd : derivativeAtZero u z τ a P y ≤ 0)
    (hd' : derivativeAtZero z u τ a P y ≤ 0) :
    relaxed false u z q τ a P y + relaxed false z u q' τ a P y ≤
      2*(9+2*P*(y-x)^2) + (f0 u*(z^2-1)+f0 z*(u^2-1)) := by
  obtain ⟨uLo, _⟩ := abs_le.mp hu
  obtain ⟨zLo, _⟩ := abs_le.mp hz
  have u0 : 0 ≤ u := by linarith
  have z0 : 0 ≤ z := by linarith
  exact (add_le_add (maximized_at_zero u z q τ a P y u0 z0 hτ hτ1 hq hq1 hd)
    (maximized_at_zero z u q' τ a P y z0 u0 hτ hτ1 hq' hq'1 hd')).trans
    (zero_pair u z τ a P x y hu hz hP)

#print axioms dyadic_tube_data
#print axioms zero_pair
#print axioms tube_pair_certificate
end
end KMeansTube
