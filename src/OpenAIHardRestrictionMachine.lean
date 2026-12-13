import OpenAIRestrictionMachineReduction
import ClaudeHardCompose

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansLP KMeansBudget KMeansRuntime Sampler Hard Format Finish GraphFromState
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open scoped Classical
noncomputable section

def HardQueryAgreement (A : RandomAccuracy ε) (K : ℕ) (q : List Bool → List Bool) : Prop :=
  ∀ (I : MetricInput),
    let Q := queryList I.d I.facilities A.depth
    let W := (blockPolynomial A).eval I.encode.length
    let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
    ∀ G ∈ Q, ∀ h : HardRestriction I.clients I.facilities I.k G, ∀ s,
      q (pairBits (I.encode,pairBits (queryCode I G,s))) =
        encodeOutcome (hardSegment I A D G h (K*Q.length) W s)

theorem query_of_hard_machine (A : RandomAccuracy ε) (K : ℕ)
    {q : List Bool → List Bool} (h : HardQueryAgreement A K q) :
    QueryAgreement A K (branchQuery hardB easyM q) := by
  intro I Q W D g hg s
  obtain ⟨G,mem,rfl⟩ := List.mem_map.mp hg
  have maskG : readMask I.n (restWord (queryCode I G)) = G := by
    simp only [queryCode,restWord_pairWord,Finish.qmask_eq,readMask_mask]
  rw [maskG]
  have test : hardB (pairBits (I.encode,queryCode I G)) =
      decide (HardRestriction I.clients I.facilities I.k G) := by
    rw [hardB_eq,Format.pairBits_eq,restWord_pairWord,hardWord_code]
  have easy : easyM (pairBits (I.encode,queryCode I G)) = mask (∅ : Finset (Fin I.n)) := by
    rw [easyM_eq,Format.pairBits_eq,restWord_pairWord,easyWord_code]
  unfold branchQuery
  simp only [extractPrefix_pairBits,discardPrefix_pairBits,test]
  by_cases hard : HardRestriction I.clients I.facilities I.k G
  · rw [segment,dite_eq_left hard]
    simpa only [decide_eq_true hard,ite_true] using h I G mem hard s
  · rw [segment,dite_eq_right hard,easy]
    simp only [decide_eq_false hard,Bool.false_eq_true,ite_false]
    rfl

theorem target_of_hard_query_machine
    (impl : ∀ (ε : ℝ), 0 < ε → ∀ (A : RandomAccuracy ε) (K : ℕ),
      ∃ (q : List Bool → List Bool), Nonempty (PolyComputes q) ∧ HardQueryAgreement A K q) :
    RandomizedMetricKMeansTarget := by
  apply target_of_query_machine
  intro ε hp A K
  obtain ⟨q,⟨machine⟩,agree⟩ := impl ε hp A K
  exact ⟨_,⟨branchQuery_computes hardB_computes easyM_computes machine⟩,query_of_hard_machine A K agree⟩

#print axioms target_of_hard_query_machine
end
end KMeansPhysicalCopies.GeneratedHistory
