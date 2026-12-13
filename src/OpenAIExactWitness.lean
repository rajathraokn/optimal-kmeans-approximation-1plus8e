import OpenAIBoxMachine
import OpenAISupportQuery
import OAI.Combinatorics.KMedianRecovery.Recovery.Rectangular

namespace KMeansBoxQuery
open OAI.MetricKMedianRecovery
open BitMachine Ellipsoid RationalLinearFeasibility
open scoped BigOperators

def rationalRows (q : Question) : List (Row q.cols) :=
  List.ofFn (fun i => integerRow (q.coeff i) (q.rhs i))

theorem encoding_eq_exact_pack (q : Question) :
    encoding q = BinaryRationalDecision.pack (rationalRows q) q.bound := by
  simp only [encoding,BinaryBoundedDecision.pack,BinaryRationalDecision.pack,rationalRows,List.length_ofFn]

/-- On the very word used by the decision adapter, one upstream run returns the
encoded rational vector satisfying the query rows. -/
theorem exact_witness (q : Question) (feasible : q.HasWitness) :
    ∃ x : Fin q.cols → ℚ,
      BinaryExactSolve.run (encoding q) = true :: RationalMatrix.rowEncode x ∧
      (∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ)) ∧ ∀ j, |x j| ≤ (q.bound : ℚ) := by
  obtain ⟨v,hv,box⟩ := feasible
  have realFeasible : ∃ w : Fin q.cols → ℝ, (∀ r ∈ rationalRows q, r.RealHolds w) ∧
      ∀ j, |w j| ≤ (q.bound : ℝ) := by
    refine ⟨fun j => (v j : ℝ), ?_, fun j => ?_⟩
    · intro r hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      simpa only [integerRow,Row.RealHolds,Row.realValue,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] using
        (Rat.cast_le (K := ℝ)).mpr (hv i)
    · simpa only [Rat.cast_abs,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr (box j)
  obtain ⟨x,xe⟩ := BinaryExactSolve.complete _ _ realFeasible
  obtain ⟨hr,hb⟩ := BinaryExactSolve.sound _ _ _ xe
  refine ⟨x, ?_, fun i => hr _ (List.mem_ofFn.mpr ⟨i,rfl⟩), hb⟩
  rw [encoding_eq_exact_pack,BinaryExactSolve.run_pack,xe]
  rfl

#print axioms exact_witness
#print axioms BinaryExactSolve.run_computes
end KMeansBoxQuery

namespace KMeansLP
open OAI.MetricKMedianRecovery.BitMachine KMeansPivot KMeansBoxQuery

end KMeansLP

open Lean Elab Command in
run_cmd do
  for decl in [`OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.run_computes] do
    for ax in (← collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
