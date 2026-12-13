import PivotCompression
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Star

namespace KMeansPivot
open Matrix
open scoped BigOperators
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A permutation expansion bound suffices for polynomial bit lengths. -/
theorem det_abs_bound (G : Matrix n n ℤ) (M : ℕ) (bound : ∀ i j, |G i j| ≤ M) :
    |G.det| ≤ (Fintype.card n).factorial * (M : ℤ)^(Fintype.card n) := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _s : Equiv.Perm n, (M : ℤ)^Fintype.card n := by
      apply Finset.sum_le_sum
      intro s _
      rw [abs_mul]
      change |(Equiv.Perm.sign s : ℤ)| * _ ≤ _
      rw [Equiv.Perm.sign_abs, one_mul, Finset.abs_prod]
      simpa using Finset.prod_le_prod₀ (fun i (_ : i ∈ Finset.univ) => abs_nonneg (G (s i) i))
        (fun i _ => bound (s i) i)
    _ = _ := by simp [Fintype.card_perm]

private abbrev rat (A : Matrix m n ℤ) : Matrix m n ℚ := A.map (Int.castRingHom ℚ)

omit [Fintype m] [DecidableEq n] in
private theorem rat_mul (M : Matrix m n ℤ) {o : Type*} (N : Matrix n o ℤ) :
    rat (M * N) = rat M * rat N :=
  funext fun i => funext fun j => (Int.castRingHom ℚ).map_matrix_mul M N i j

omit [Fintype m] [DecidableEq n] in
private theorem rat_vec (A : Matrix m n ℤ) (b : n → ℤ) :
    (fun i => ((A *ᵥ b) i : ℚ)) = rat A *ᵥ (fun j => (b j : ℚ)) :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec A b i

section Support
variable {ι : Type*} [LinearOrder ι]

def rationalRow (r : ι → ℤ) (i : ι) : ℚ := r i

end Support
end KMeansPivot
