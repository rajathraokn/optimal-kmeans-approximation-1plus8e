import OpenAIMetricAssignment
import ComputedGridPlans
import OpenAIMetricGuarantee

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansLP KMeansBudget
attribute [local instance] KMeansLP.claudeLabelOrder
attribute [local instance high] KMeansLP.claudeLabelDecEq
noncomputable section

/-- All data-dependent choices in the restricted table and plans are explicit.
The assignment is decoded from the word of OpenAI's exact LP machine. -/
def solverStageInputs {ε : ℝ} (I : MetricInput) (E : FixedAccuracy ε) : I.StageInputs E := by
  intro G hg
  have hn := Finset.card_pos.mp (lt_trans I.positive (hardRestriction_big hg))
  let W := MetricSolver.assignment I G hn
  let data := constructPlans I.d I.clients G I.k (2^E.exponent) W E.error E.grid
  refine ⟨W,data.1,data.2,?_⟩
  have hd := I.rationalMetric
  exact constructPlans_spec I.d I.clients G I.k (2^E.exponent) (by positivity) E.even_grid W E.error
    E.positive (by exact_mod_cast E.small) E.grid hd.separated (hardRestriction_hard hg)
    hd.diag hd.sym hd.nn hd.tri

def inputLaw {ε : ℝ} (A : RandomAccuracy ε) (K : ℕ) (I : MetricInput) :=
  metricLaw I A K (I.explicitGrids A.plan (solverStageInputs I A.plan))

/-- The fair-bit approximation law on the rational metric input, including
the exact LP and grid construction, with no supplied grids or oracle. -/
theorem input_guarantee (ε : ℝ) (hp : 0 < ε) :
    ∃ (A : RandomAccuracy ε) (K : ℕ), ∀ I : MetricInput,
      let out := inputLaw A K I
      eventMass out Option.isNone ≤ 1/3 ∧ ∀ w S, (w,some S) ∈ out.atoms →
        S ⊆ I.facilities ∧ S.card=I.k ∧ ∀ O ⊆ I.facilities, O.card=I.k →
          (rationalCost I.d I.clients S:ℝ) ≤ (1+8/Real.exp 1+ε)*rationalCost I.d I.clients O := by
  obtain ⟨A,K,h⟩ := metric_guarantee ε hp
  exact ⟨A,K,fun I => h I (I.explicitGrids A.plan (solverStageInputs I A.plan))⟩

#print axioms solverStageInputs
#print axioms input_guarantee
end
end KMeansPhysicalCopies.GeneratedHistory
