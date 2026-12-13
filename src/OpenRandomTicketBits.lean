import Mathlib.Tactic
namespace KMeansHistory
noncomputable section
open scoped BigOperators

/-- A uniform binary block up to the next power of two accepts more than
half its values when sampling an exact uniform ticket in [0,D). -/
theorem random_ticket_bits (D : ℕ) (dp : 0 < D) : 2^(Nat.log2 D+1) ≤ 2*D ∧ D ≤ 2^(Nat.log2 D+1) :=
  by
    rw [Nat.log2_eq_log_two]
    have low := Nat.pow_log_le_self 2 (show D ≠ 0 by omega)
    have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
    rw [pow_succ] at high ⊢
    rw [Nat.mul_comm] at high
    exact ⟨by nlinarith, by linarith⟩
#print axioms random_ticket_bits
end
end KMeansHistory
