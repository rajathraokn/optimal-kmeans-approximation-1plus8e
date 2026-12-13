import KMeansBoxQuery
import LPFeasibilityBox

namespace KMeansLP
open Matrix KMeansBoxQuery
open scoped BigOperators

/-- The box size is the small-witness bound already proved for the k-means LP. -/
def feasibilityQuestion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (K : ℕ) :
    Question := ⟨m, n, A, b, certificateBound m K⟩

theorem feasibilityQuestion_correct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (K : ℕ) (kp : 1 ≤ K) (ab : ∀ i j, |A i j| ≤ (K : ℤ)) (bb : ∀ i, |b i| ≤ (K : ℤ)) :
    (feasibilityQuestion A b K).HasWitness ↔
      ∃ x : Fin n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ x ≤ fun i => (b i : ℚ) := by
  constructor
  · rintro ⟨x,rows,_⟩
    exact ⟨x,rows⟩
  · intro feasible
    obtain ⟨x,rows,box⟩ := small_free_solution A b K kp ab bb feasible
    exact ⟨x,rows,by simpa [feasibilityQuestion] using box⟩

#print axioms feasibilityQuestion_correct
end KMeansLP
