import Mathlib.Tactic
namespace KMeansLP
noncomputable section

/-- Polynomial row bound after restricting clients and facilities. -/
theorem lp_joint_dimension_bound (a b N : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    6*a*b + 2*a + 6*b + 3 ≤ 6*N^2 + 8*N + 3 :=
  by
    nlinarith [ha, hb]
#print axioms lp_joint_dimension_bound
end
end KMeansLP
