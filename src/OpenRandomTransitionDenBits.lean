import Mathlib.Tactic
namespace KMeansHistory
noncomputable section
open scoped BigOperators

/-- A transition with at most S explicitly stored atoms and B-bit denominators uses at most S*B+1 bits per ticket block. -/
theorem random_transition_den_bits (qs : List ℚ) (S B : ℕ) (size : qs.length ≤ S)
    (bound : ∀ q ∈ qs, q.den ≤ 2^B) : (qs.map Rat.den).prod ≤ 2^(S*B) :=
  by
    suffices h : (qs.map Rat.den).prod ≤ 2^(qs.length*B) from
      h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B size))
    clear size
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have head := bound q (List.mem_cons_self ..)
      have tail := ih (fun r hr => bound r (List.mem_cons_of_mem q hr))
      have mult := Nat.mul_le_mul head tail
      simpa only [List.map_cons,List.prod_cons,List.length_cons,Nat.succ_mul,pow_add,Nat.mul_comm] using mult
#print axioms random_transition_den_bits
end
end KMeansHistory
