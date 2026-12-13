import OpenAIGeneratedExact

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory
open scoped Classical
noncomputable section

/-- Runs the generated graph and action laws on every hard restriction of the
given grid family, then applies the project's exact-k finishing map. -/
def metricLaw (I : MetricInput) (A : RandomAccuracy ε) (K : ℕ) (D : I.BudgetedGrids A.plan) :
    Law (Option (Finset (Fin I.n))) :=
  letI : MetricSpace (Fin I.n) := I.space
  let q := (queryList I.d I.facilities A.depth).length
  generatedLaw A I.d (fun _ _ => rfl) I.clients I.facilities I.k D.count D.build (K*q)

/-- For each fixed accuracy, one choice of parameters works for every input
and every valid preparation. This theorem concerns the finite fair-bit law.
The input-to-grid machine is an additional computation. -/
theorem metric_guarantee (ε : ℝ) (hp : 0 < ε) :
    ∃ (A : RandomAccuracy ε) (K : ℕ), ∀ (I : MetricInput) (D : I.BudgetedGrids A.plan),
      let out := metricLaw I A K D
      eventMass out Option.isNone ≤ 1/3 ∧
        ∀ w S, (w,some S) ∈ out.atoms → S ⊆ I.facilities ∧ S.card=I.k ∧
          ∀ O ⊆ I.facilities, O.card=I.k →
            (rationalCost I.d I.clients S:ℝ) ≤ (1+8/Real.exp 1+ε)*rationalCost I.d I.clients O := by
  obtain ⟨A⟩ := random_accuracy ε hp
  obtain ⟨K,big⟩ := exists_nat_gt (3/A.success)
  have pay := ((div_lt_iff₀ (A.success_pos hp)).mp big).le
  refine ⟨A,K,fun I D => ?_⟩
  let : MetricSpace (Fin I.n) := I.space
  let q := (queryList I.d I.facilities A.depth).length
  refine ⟨generated_timeout A I.d (fun _ _ => rfl) I.clients I.facilities I.k D.count D.build hp K pay,?_⟩
  intro w S hit
  have cmp (O : Finset (Fin I.n)) (sub : O ⊆ I.facilities) (card : O.card=I.k) :=
    generated_sound A I.d (fun _ _ => rfl) I.clients I.facilities I.k D.count D.build hp
      (K*q) w S hit O sub (Finset.card_pos.mp (card ▸ I.positive)) card
  obtain ⟨O,sub,card⟩ := Finset.exists_subset_card_eq I.capacity
  exact ⟨(cmp O sub card).1,(cmp O sub card).2.1,fun O s k => (cmp O s k).2.2.2⟩

#print axioms metric_guarantee
end
end KMeansPhysicalCopies.GeneratedHistory
