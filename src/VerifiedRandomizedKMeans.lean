import RandomizedInput
import RandomRoundWork
import OpenRandomCompressedTable
import KRVerifiedKernel
import Lean.Util.CollectAxioms
namespace KMeansHistory
open KMeansPhysicalCopies
open scoped Classical
noncomputable section

/-- Finite-budget randomized law for the encoded rational metric. A timeout
is detectable. Its probability is bounded in verified_randomized_kmeans. -/
def MetricInput.randomizedLaw (I : MetricInput) (A : RandomAccuracy ε) (K : ℕ) :
    Law (Option (Finset (Fin I.n))) :=
  letI : MetricSpace (Fin I.n) := I.space
  let grids := I.budgetedGrids A.plan
  let m := (queryList I.d I.facilities A.depth).length
  exactLaw A I.d (fun _ _ => rfl) I.clients I.facilities I.k (fun G => Fin (grids.count G)) grids.build (K*m)

/-- The fixed constant K and search depth depend only on ε. Every completed
output has exact cardinality and satisfies the approximation simultaneously
for every eligible comparison. The cap bounds sampled histories, and the
machine cost of generating their LP/grid inputs is a separate obligation. -/
theorem verified_randomized_kmeans (ε : ℝ) (hp : 0 < ε) :
    ∃ (A : RandomAccuracy ε) (K : ℕ), ∀ I : MetricInput,
      let m := (queryList I.d I.facilities A.depth).length
      let out := I.randomizedLaw A K
      m*(K*m) ≤ K*((1+I.encode.length^2)^A.depth)^2 ∧
      eventMass out Option.isNone ≤ 1/3 ∧
      ∀ w S, (w,some S) ∈ out.atoms →
        S ⊆ I.facilities ∧ S.card=I.k ∧
        ∀ O ⊆ I.facilities, O.card=I.k → (rationalCost I.d I.clients S:ℝ) ≤
          (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ) := by
  obtain ⟨A⟩ := random_accuracy ε hp
  obtain ⟨K,big⟩ := exists_nat_gt (3/A.success)
  have pay := ((div_lt_iff₀ (A.success_pos hp)).mp big).le
  refine ⟨A,K,fun I => ?_⟩
  letI : MetricSpace (Fin I.n) := I.space
  let grids := I.budgetedGrids A.plan
  let labels := fun G => Fin (grids.count G)
  let m := (queryList I.d I.facilities A.depth).length
  have bound : m ≤ (1+I.encode.length^2)^A.depth := by
    have cap : I.facilities.card ≤ I.encode.length :=
      (show I.facilities.card ≤ I.n by simpa using Finset.card_le_univ I.facilities).trans I.dimension_length
    exact (queryList_bound I.d I.facilities A.depth).trans (by gcongr)
  refine ⟨?_,exact_timeout A I.d (fun _ _ => rfl) I.clients I.facilities I.k labels grids.build
    hp KReplay.verified_kernel K pay,?_⟩
  · change m*(K*m) ≤ _
    rw [show m*(K*m) = K*m^2 by ring]
    exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left bound 2)
  · intro w S hit
    have guarantee O (sub : O ⊆ I.facilities) (card : O.card=I.k) :=
      exact_sound A I.d (fun _ _ => rfl) I.clients I.facilities I.k labels grids.build hp
        KReplay.verified_kernel (K*m) w S hit O sub (Finset.card_pos.mp (card ▸ I.positive)) card
    obtain ⟨O,sub,card⟩ := Finset.exists_subset_card_eq I.capacity
    exact ⟨(guarantee O sub card).1,(guarantee O sub card).2.1,fun O sub card => (guarantee O sub card).2.2.2⟩

/-- Independent restarts of the same prepared instance attain any desired
confidence. The expected number of batches through any stopping horizon
is at most 3/2; all successfully returned sets retain the original guarantee. -/
theorem verified_randomized_restarts (ε : ℝ) (hp : 0 < ε) :
    ∃ (A : RandomAccuracy ε) (K : ℕ), ∀ (I : MetricInput) (N : ℕ),
      let out := I.randomizedLaw A K
      eventMass (retryLaw out Option.isSome N) Option.isNone ≤ (1/3:ℝ)^N ∧
      (∑ i ∈ Finset.range N, eventMass (retryLaw out Option.isSome i) Option.isNone) ≤ 3/2 ∧
      ∀ w S, (w,some (some S)) ∈ (retryLaw out Option.isSome N).atoms → S ⊆ I.facilities ∧ S.card=I.k ∧
        ∀ O ⊆ I.facilities, O.card=I.k → (rationalCost I.d I.clients S:ℝ) ≤
          (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ) := by
  obtain ⟨A,K,h⟩ := verified_randomized_kmeans ε hp
  refine ⟨A,K,fun I N => ?_⟩
  have work := restart_batch (I.randomizedLaw A K) (h I).2.1 N
  refine ⟨work.1,work.2,fun w S hit => ?_⟩
  obtain ⟨v,hv⟩ := retry_source (I.randomizedLaw A K) Option.isSome N hit
  exact (h I).2.2 v S hv

/-- The fair-bit interpretation and the instrumented tape are two executions
of runWithBlocks. The clock counts every consumed block before stopping. -/
theorem verified_fair_bit_program (ε : ℝ) (hp : 0 < ε) :
    ∃ (A : RandomAccuracy ε) (K : ℕ), ∀ I : MetricInput,
      let out := @MetricInput.runWithBlocks _ Law lawMonad I (fun σ => @drawBlock σ Law lawMonad (fun _ => fairBit)) A K
      (∀ tape, usesAtMost (I.runWithBlocks (fun _ => meteredBlock tape) A K)
        (K*((1+I.encode.length^2)^A.depth)^2*A.plan.schedule.rounds)) ∧
      eventMass out Option.isNone ≤ 1/3 ∧
      ∀ w S, (w,some S) ∈ out.atoms → S ⊆ I.facilities ∧ S.card=I.k ∧
        ∀ O ⊆ I.facilities, O.card=I.k → (rationalCost I.d I.clients S:ℝ) ≤
          (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ) := by
  obtain ⟨A,K,h⟩ := verified_randomized_kmeans ε hp
  refine ⟨A,K,fun I => ?_⟩
  have eq : @MetricInput.runWithBlocks _ Law lawMonad I (fun σ => @drawBlock σ Law lawMonad (fun _ => fairBit)) A K =
      I.randomizedLaw A K := I.fair_program A K
  dsimp only
  rw [eq]
  refine ⟨fun tape count => ?_,(h I).2⟩
  apply (I.tape_blocks A K tape count).trans
  apply Nat.add_le_add_left
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (h I).1

#print axioms verified_fair_bit_program
#print axioms verified_randomized_restarts
#print axioms verified_randomized_kmeans
end
end KMeansHistory

open Lean Elab Command in
run_cmd do
  for n in [`KMeansHistory.verified_fair_bit_program, `KMeansPivot.random_compressed_table,
      `KMeansPhysicalCopies.orderedRound_scan, `KMeansHistory.conditional_block_width, `KMeansHistory.random_bind_width, `KMeansPhysicalCopies.orderedRound_rows, `KMeansHistory.verified_randomized_kmeans, `KMeansHistory.verified_randomized_restarts, `KMeansHistory.one_block_exact, `KMeansHistory.drawTickets_limit, `KMeansHistory.bitPath_dominates,
      `KMeansPhysicalCopies.sampleRestriction_is_drawPlan, `KMeansHistory.retry_expected_draws] do
    for ax in (← collectAxioms n) do
      unless [`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"

