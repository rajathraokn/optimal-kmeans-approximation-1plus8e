import PreparedExact
import GridParameters

namespace KMeansPhysicalCopies
open KMeansHistory KMeansGridPrecision
open scoped Classical
noncomputable section

/-- All constants for both grid preparation and adaptive histories are fixed
before reading the input or enumerating facility restrictions. -/
structure FixedAccuracy (ε : ℝ) where
  error : ℚ
  exponent : ℕ
  schedule : Schedule (2^exponent) (error:ℝ)
  grid : Parameters (2^exponent) error
  depth : ℕ
  positive : 0<error
  small : (error:ℝ)<1
  even_grid : Even (2^exponent)
  tolerance : (((1+8/Real.exp 1)+(error:ℝ))*(1+error)^2+(error:ℝ)^2)/(1-error)
    ≤ 1+8/Real.exp 1+ε/2
  positive_depth : 0<depth
  budget : 5184*((schedule.allowance error):ℝ)*(1+(1+8/Real.exp 1+ε/2)+ε/2)≤(ε/2)*depth

theorem fixed_accuracy (ε : ℝ) (he : 0<ε) : Nonempty (FixedAccuracy ε) := by
  obtain ⟨h,hp,small,tol,bound⟩ := accuracy_constants ε he
  obtain ⟨n,two,grid⟩ := parameters_exist h hp
  obtain ⟨s,hs,⟨sched⟩⟩ := schedule_exists n (h:ℝ) (by exact_mod_cast hp)
  obtain ⟨pr⟩ := grid (2^s) hs
  obtain ⟨t,ht,dep⟩ := bound (sched.allowance h)
  have even : Even (2^s) := by
    cases s with
    | zero => norm_num at hs; omega
    | succ a => exact ⟨2^a,by rw [pow_succ]; omega⟩
  exact ⟨⟨h,s,sched,pr,t,hp,small,even,tol,ht,dep⟩⟩

#print axioms fixed_accuracy
end
end KMeansPhysicalCopies
