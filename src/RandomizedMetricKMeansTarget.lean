import MetricInput

namespace KMeansHistory

/-- A nonempty output word is a mask for exactly k eligible centers.
The squared-distance cost bound holds against every eligible k-set. -/
def MetricInput.goodKMeansMask (I : MetricInput) (ε : ℝ) (out : List Bool) : Prop :=
  let S := readMask I.n out
  out.length = I.n ∧ S ⊆ I.facilities ∧ S.card = I.k ∧
    ∀ O ⊆ I.facilities, O.card = I.k →
      (rationalCost I.d I.clients S : ℝ) ≤
        (1 + 8 / Real.exp 1 + ε) * (rationalCost I.d I.clients O : ℝ)

/-- The randomized polynomial bit-time target. The input word consists of the
framed instance followed by independent uniform bits. The empty output denotes
timeout. Both the random-bit budget and machine are fixed for each accuracy. -/
def RandomizedMetricKMeansTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (coins : Polynomial ℕ) (run : List Bool → List Bool),
    ∃ B : Turing.TM2ComputableInPolyTime bitEncoding bitEncoding run,
      (∀ a, Finite (B.tm.Γ a)) ∧ ∀ I : MetricInput,
        let Seed := Fin (coins.eval I.encode.length) → Bool
        let out := fun s : Seed => run (frame I.encode ++ List.ofFn s)
        (∀ s, out s = [] ∨ I.goodKMeansMask ε (out s)) ∧
        2 * Fintype.card Seed ≤ 3 * (Finset.univ.filter (fun s : Seed => out s ≠ [])).card

end KMeansHistory
