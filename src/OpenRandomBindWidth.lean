import FiniteHistory
namespace KMeansHistory
noncomputable section

/-- A graph draw followed by a conditional trigger draw adds their denominator bit budgets. -/
theorem random_bind_width (l : Law σ) (next : σ → Law τ) (B C : ℕ)
    (outer : ∀ a ∈ l.atoms, a.1.den ≤ 2^B)
    (inner : ∀ a ∈ l.atoms, ∀ b ∈ (next a.2).atoms, b.1.den ≤ 2^C) :
    ∀ z ∈ (bind l next).atoms, z.1.den ≤ 2^(B+C) :=
  by
    intro z hz
    rcases List.mem_flatMap.1 hz with ⟨a, ha, hz⟩
    rcases List.mem_map.1 hz with ⟨b, hb, rfl⟩
    have hden : (a.1 * b.1).den ∣ a.1.den * b.1.den := Rat.mul_den_dvd _ _
    have hden' : (a.1 * b.1).den ≤ a.1.den * b.1.den := Nat.le_of_dvd (Nat.mul_pos a.1.pos b.1.pos) hden
    have hB : a.1.den ≤ 2 ^ B := outer a ha
    have hC : b.1.den ≤ 2 ^ C := inner a ha b hb
    have hmul : a.1.den * b.1.den ≤ 2 ^ B * 2 ^ C := Nat.mul_le_mul hB hC
    have hpow : a.1.den * b.1.den ≤ 2 ^ (B + C) := by
      simpa [pow_add, mul_comm] using hmul
    exact le_trans hden' hpow
#print axioms random_bind_width
end
end KMeansHistory
