import LPRestricted
import GridParameters
import InputToStars

namespace KMeansLP
open KMeansHistory KMeansNearestPieces KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces
open scoped BigOperators

variable [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k : ℕ)
variable (W : Assignment (fun (j:C) (i:G) => d j i) k)

def lpFloor (h : ℚ) : ℚ :=
  h*dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent/(C.card+1)

omit [LinearOrder X] in
theorem hard_nonempty (hard : ¬(C ⊆ G ∧ C.card≤k)) : C.Nonempty := by
  by_contra empty
  have eq := Finset.not_nonempty_iff_eq_empty.mp empty
  subst C
  exact hard (by simp)

theorem floor_init (h : ℚ) (hp : 0<h) (separated : ∀ i j, d i j=0 → i=j)
    (hard : ¬(C ⊆ G ∧ C.card≤k)) :
    0<lpFloor d C G k W h ∧ (C.card:ℚ)*lpFloor d C G k W h ≤
      h*dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent := by
  have pos := assignment_positive d C G k W separated hard
  let V := h*dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent
  have vp : 0<V := mul_pos hp pos
  have div : (0:ℚ)<C.card+1 := by positivity
  have size : (C.card:ℚ)≤C.card+1 := by linarith
  change 0<V/(C.card+1) ∧ (C.card:ℚ)*(V/(C.card+1))≤V
  refine ⟨div_pos vp div,?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ div).mpr
  simpa only [mul_comm V] using mul_le_mul_of_nonneg_right size vp.le

theorem opening_data (cn : C.Nonempty) :
    (∀ i ∈ G, 0≤extendZero G W.opening i ∧ extendZero G W.opening i≤1) ∧
    1≤∑ i ∈ G,extendZero G W.opening i ∧ (∑ i ∈ G,extendZero G W.opening i)≤k := by
  obtain ⟨j,hj⟩ := cn
  rw [sum_extend]
  refine ⟨fun i hi => ?_,(W.unit ⟨j,hj⟩).trans (Finset.sum_le_sum (fun i _ => (W.linked ⟨j,hj⟩ i).2)),W.cap⟩
  simpa only [extendZero,dif_pos hi] using W.boxed ⟨i,hi⟩

end KMeansLP
