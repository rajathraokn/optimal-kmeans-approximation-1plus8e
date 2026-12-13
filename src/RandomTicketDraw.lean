import RandomFairBits
namespace KMeansHistory

noncomputable def ticketFraction (l : Law σ) : ℝ := (ticketDen l:ℝ)/2^(Nat.log2 (ticketDen l)+1)

theorem ticketFraction_bounds (l : Law σ) : 1/2 ≤ ticketFraction l ∧ ticketFraction l ≤ 1 := by
  constructor
  · have cap : (2:ℝ)^(Nat.log2 (ticketDen l)+1) ≤ 2*ticketDen l := by exact_mod_cast (ticket_block_size l).1
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast (ticket_block_size l).2

end KMeansHistory
