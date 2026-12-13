import Mathlib.Tactic
namespace KMeansLP
noncomputable section

/-- Exponent in the certificate height bound after a dimension bound. -/
theorem lp_certificate_exponent_bound (m T N : ℕ) (h : m ≤ T) :
    m*(2*m+2*(4*N+1)+1) ≤ T*(2*T+8*N+3) :=
  by
    
    
    
    
    
    
    
    
    
    
    
    nlinarith [mul_self_nonneg (m - T), sq_nonneg (m - T), sq_nonneg (m - T), sq_nonneg (m - T)]
#print axioms lp_certificate_exponent_bound
end
end KMeansLP
