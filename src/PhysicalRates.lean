import PhysicalStepEstimate
import Accuracy

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped BigOperators Classical
noncomputable section

def valueRate (Δ : ℕ) (g ζ η ℓ : ℝ) := 4*g+153*ζ+η+64*(Δ:ℝ)^2*ℓ
def radiusRate (Δ : ℕ) (φ ℓ : ℝ) := 650*(Δ:ℝ)^4*(φ+ℓ)

theorem probability_le (clock : Clock Δ) : (clock.p:ℝ) ≤ 2*(clock.ℓ:ℝ) := by
  have one : (1:ℚ)≤Δ := by exact_mod_cast clock.positive
  have ld := mul_le_mul_of_nonneg_left one clock.nonnegative
  rw [mul_one,clock.rate] at ld
  exact_mod_cast ld

theorem collision_uniform (clock : Clock Δ) (n : ℕ) (size : n≤Δ^2) (R : ℝ) (rn : 0≤R) :
    collisionAllowance Δ n (clock.p:ℝ) (clock.φ:ℝ) R ≤
      (clock.ℓ:ℝ)*radiusRate Δ (clock.φ:ℝ) clock.ℓ*R := by
  let D := (Δ:ℝ)
  let l := (clock.ℓ:ℝ)
  let f := (clock.φ:ℝ)
  have dn : 1≤D := by dsimp [D]; exact_mod_cast clock.positive
  have ln : 0≤l := by dsimp [l]; exact_mod_cast clock.tick
  have fn : 0≤f := by dsimp [f]; exact_mod_cast clock.boost.1
  have pn : (0:ℝ)≤clock.p := by exact_mod_cast clock.nonnegative
  have nN : (n:ℝ)≤D^2 := by dsimp [D]; exact_mod_cast size
  have pp := probability_le clock
  have D2 : D^2≤D^4 := pow_le_pow_right₀ dn (by decide)
  have tail : 38*D^2*f ≤ 650*D^4*f := by
    apply mul_le_mul_of_nonneg_right _ fn
    nlinarith only [D2,sq_nonneg (D^2)]
  have lterm : 646*D^4*l ≤ 650*D^4*l := by gcongr; norm_num
  calc
    _ ≤ (38*R)*(D^2)*((D^2*(2*l)^2+(2*l)*f)/2)+(3/2:ℝ)*(38*R)*(D^2)^2*((5/2:ℝ)*(2*l)^2) := by
      unfold collisionAllowance
      gcongr
    _ = l*R*(646*D^4*l+38*D^2*f) := by ring
    _ ≤ l*R*(650*D^4*l+650*D^4*f) := mul_le_mul_of_nonneg_left (add_le_add lterm tail) (mul_nonneg ln rn)
    _ = _ := by dsimp [radiusRate,D,l,f]; ring

end
end KMeansPhysicalCopies
