import PhysicalDrift
import PhysicalTimeAdvance
import PhysicalGenerator
import PhysicalTracked

/-! Conditional (19) for actual selected and forced updates at the
chosen graph and at the next exponential clock. -/
namespace KMeansPhysicalCopies
open KMeansSquared
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

theorem expect_shift {T : Type*} (L : KMeansHistory.Law T) (X Y : T → ℝ) :
    KMeansHistory.expect L X = KMeansHistory.expect L (fun w => X w-Y w)+KMeansHistory.expect L Y := by
  rw [← KMeansHistory.exp_add]
  apply congrArg; funext w; ring

theorem expect_offset {T : Type*} (L : KMeansHistory.Law T) (X : T → ℝ) (v : ℝ) :
    KMeansHistory.expect L X-v = KMeansHistory.expect L (fun w => X w-v) := by
  have cmp := expect_shift L X (fun _ => v)
  rw [KMeansHistory.exp_const] at cmp
  linarith

def collisionAllowance (Δ n : ℕ) (p φ R : ℝ) :=
  (38*R)*n*(((Δ:ℝ)^2*p^2 + p*φ)/2)+(3/2:ℝ)*(38*R)*(n:ℝ)^2*((5/2:ℝ)*p^2)

end
end KMeansPhysicalCopies
