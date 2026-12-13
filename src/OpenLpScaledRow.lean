import Mathlib.Tactic
namespace KMeansLP
noncomputable section
open scoped BigOperators

/-- An integer dot product certifies the value of one row of a rational LP witness. -/
theorem lp_scaled_row {ι : Type*} (T : Finset ι) (A v : ι → ℤ)
    (x : ι → ℚ) (D : ℕ) (rep : ∀ i ∈ T, (v i:ℚ) = D*x i) :
    ((∑ i ∈ T, A i*v i : ℤ):ℚ) = D*(∑ i ∈ T, (A i:ℚ)*x i) :=
  by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    
    rw [rep i hi]
    
    ring
#print axioms lp_scaled_row
end
end KMeansLP
