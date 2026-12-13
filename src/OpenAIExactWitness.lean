import OpenAIKMeansLP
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

/-- A single polynomial-time run supplies the actual vector used in the original equations.
Coordinates outside S need not be zero because the equations only sum over S. -/
theorem one_exact_support_run {R : Type*} {n : ℕ} (ids : List R)
    (A : R → Fin n → ℚ) (b : R → ℚ) (S : Finset (Fin n)) {Q K : ℕ}
    (qp : 0 < Q) (kp : 1 ≤ K) (ab : ∀ i ∈ ids, ∀ j, Scaled Q K (A i j))
    (bb : ∀ i ∈ ids, Scaled Q K (b i)) (feasible : SupportFeasible ids A b S) :
    ∃ x : Fin n → ℚ,
      BinaryExactSolve.run (encoding (scaledSupportQuestion ids A b Q K S)) =
        true :: RationalMatrix.rowEncode x ∧
      (∀ j, 0 ≤ x j) ∧ ∀ i ∈ ids, moment S (A i) x = b i := by
  obtain ⟨x,run,rows,_⟩ := exact_witness _ ((scaledSupportQuestion_correct ids A b S qp kp ab bb).mpr feasible)
  exact ⟨x,run,scaledSupportQuestion_solution ids A b S qp ab bb x rows⟩

/-- The selected vector is the actual output of the TM2 machine. A bound on the
input word gives a polynomial step bound and a polynomial output-length bound. -/
theorem one_exact_support_machine {R : Type*} {n : ℕ} (ids : List R)
    (A : R → Fin n → ℚ) (b : R → ℚ) (S : Finset (Fin n)) {Q K L : ℕ}
    (qp : 0 < Q) (kp : 1 ≤ K) (ab : ∀ i ∈ ids, ∀ j, Scaled Q K (A i j))
    (bb : ∀ i ∈ ids, Scaled Q K (b i)) (feasible : SupportFeasible ids A b S)
    (size : (encoding (scaledSupportQuestion ids A b Q K S)).length ≤ L) :
    let M := BinaryExactSolve.run_computes
    let word := encoding (scaledSupportQuestion ids A b Q K S)
    ∃ x : Fin n → ℚ,
      Nonempty (Turing.TM2OutputsInTime M.program.machine word (some (true :: RationalMatrix.rowEncode x)) (M.time.eval L)) ∧
      (true :: RationalMatrix.rowEncode x).length ≤ M.lengthPolynomial.eval L ∧
      (∀ j, 0 ≤ x j) ∧ ∀ i ∈ ids, moment S (A i) x = b i := by
  intro M word
  obtain ⟨x,run,ok⟩ := one_exact_support_run ids A b S qp kp ab bb feasible
  have h := M.outputs word
  have l := M.length_bound word
  change BinaryExactSolve.run word = _ at run
  rw [run] at h l
  exact ⟨x, ⟨⟨h.toEvalsTo, h.steps_le_m.trans (polynomial_monotone _ size)⟩⟩,
    l.trans (polynomial_monotone _ size), ok⟩

#print axioms one_exact_support_machine
#print axioms one_exact_support_run
end KMeansLP

open Lean Elab Command in
run_cmd do
  for decl in [`KMeansLP.one_exact_support_machine, `KMeansLP.one_exact_support_run, `OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.run_computes] do
    for ax in (← collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
