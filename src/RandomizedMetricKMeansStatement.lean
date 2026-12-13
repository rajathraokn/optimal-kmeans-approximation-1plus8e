import RandomizedMetricKMeansProof
import ClaudeTargetRestatement

/-! The public theorem with the input law, cost and success predicate written out.
The equivalence below also checks the previous finite-encoding formulation. -/
namespace KMeansHistory

theorem randomized_metric_kmeans_explicit :
    ∀ ε : ℝ, 0 < ε → ∃ (coins : Polynomial ℕ) (run : List Bool → List Bool),
      ∃ B : Turing.TM2ComputableInPolyTime bitEncoding bitEncoding run,
        (∀ a, Finite (B.tm.Γ a)) ∧ ∀ I : MetricInput,
          let Seed := Fin (coins.eval I.encode.length) → Bool
          let out := fun s : Seed => run (frame I.encode ++ List.ofFn s)
          (∀ s, out s = [] ∨
            let S := readMask I.n (out s)
            (out s).length = I.n ∧ S ⊆ I.facilities ∧ S.card = I.k ∧
              ∀ O ⊆ I.facilities, O.card = I.k →
                (rationalCost I.d I.clients S : ℝ) ≤
                  (1 + 8 / Real.exp 1 + ε) * (rationalCost I.d I.clients O : ℝ)) ∧
          2 * Fintype.card Seed ≤ 3 * (Finset.univ.filter (fun s : Seed => out s ≠ [])).card :=
  randomized_metric_kmeans

theorem randomized_metric_kmeans_legacy : Legacy420.RandomizedMetricKMeansTarget :=
  Legacy420.randomizedTarget_iff_legacy.mp randomized_metric_kmeans

#print axioms randomized_metric_kmeans
#print axioms randomized_metric_kmeans_explicit
#print axioms randomized_metric_kmeans_legacy
end KMeansHistory

