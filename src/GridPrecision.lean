import PlannedEstimator
import Mathlib.Topology.Instances.Rat

/-! A rational one-parameter choice for GP.30. The costs below have their
removable singularities cancelled so their bounds follow at r = 0. -/
namespace KMeansGridPrecision
open Filter
open scoped Topology

def invMass (r : ℚ) := 1/(1-r/8)
def far (r : ℚ) :=
  max (invMass r) ((1+2*r/(1-r^2/4-r))^2)*((1+r/4)/(1-r/4))^2+
    4*r^10*(1+r^2/4+r)^2

def near (r : ℚ) :=
  invMass r+(5/4)*6*(16*r^2+64*(1+r))^2*r^4

def penalty (r : ℚ) := 16*r^12*(1+r^12)

theorem usable_parameter (h : ℚ) (hp : 0<h) :
    ∃ r : ℚ, 0<r ∧ r<1/4 ∧ far r<1+h/4 ∧ near r<1+h/4 ∧ penalty r<h/4 := by
  have far0 : ContinuousAt far 0 := by unfold far invMass; fun_prop (disch := norm_num)
  have near0 : ContinuousAt near 0 := by unfold near invMass; fun_prop (disch := norm_num)
  have pen0 : ContinuousAt penalty 0 := by unfold penalty; fun_prop
  have a := (tendsto_order.mp far0.tendsto).2 (1+h/4) (by norm_num [far,invMass]; positivity)
  have b := (tendsto_order.mp near0.tendsto).2 (1+h/4) (by norm_num [near,invMass]; positivity)
  have c := (tendsto_order.mp pen0.tendsto).2 (h/4) (by norm_num [penalty]; positivity)
  obtain ⟨e,ep,hball⟩ := Metric.eventually_nhds_iff.mp (a.and (b.and c))
  obtain ⟨r,rp,ru⟩ := exists_rat_btwn (lt_min ep (by norm_num : (0:ℝ)<1/4))
  have p : 0<r := by exact_mod_cast rp
  have sm : r<1/4 := by
    have := ru.trans_le (min_le_right ..)
    apply (Rat.cast_lt (K:=ℝ)).mp
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using this
  have m : dist r (0:ℚ)<e := by simpa only [Rat.dist_eq,Rat.cast_zero,sub_zero,abs_of_pos rp] using ru.trans_le (min_le_left ..)
  exact ⟨r,p,sm,hball m⟩

/-- For every sufficiently fine denominator, the near-client smoothing
uses two rational constants ν = 3γ and σ = 6γ. -/
theorem variance_bound (r g : ℚ) (rp : 0<r) (sm : r<1/4) (gn : 0≤g) (fine : g≤(r^12)^2) :
    2*g + 2*(invMass r)^2*((r^12)^2+g*(1+r^12))+g*invMass r ≤ (6*r^12)^2 := by
  let γ := r^12
  have γn : 0≤γ := pow_nonneg rp.le _
  have one : γ≤1 := pow_le_one₀ rp.le (by linarith) 
  have den : 0<1-r/8 := by linarith
  have K : 0 ≤ invMass r := div_nonneg zero_le_one den.le
  have ku : invMass r≤2 := (div_le_iff₀ den).mpr (by linarith)
  have k2 : (invMass r)^2 ≤ 4 := by have := pow_le_pow_left₀ K ku 2; norm_num at this ⊢; exact this
  have gg : g*(1+γ)≤γ^2*2 := mul_le_mul fine (by linarith) (by positivity) (sq_nonneg _)
  have term := mul_le_mul k2 (add_le_add_right gg (γ^2)) (by positivity) (by norm_num)
  have last : g*invMass r≤γ^2*2 := mul_le_mul fine ku K (sq_nonneg _)
  change g≤γ^2 at fine
  change 2*g+2*(invMass r)^2*(γ^2+g*(1+γ))+g*invMass r ≤ (6*γ)^2
  nlinarith only [term,last,fine,sq_nonneg γ]

#print axioms usable_parameter
#print axioms variance_bound
end KMeansGridPrecision
