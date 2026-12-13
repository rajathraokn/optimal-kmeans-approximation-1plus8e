import KMeansBoxQuery
import OAI.Combinatorics.KMedianRecovery.Recovery.BoundedDecision
import OAI.Combinatorics.KMedianRecovery.Recovery.FacePoint

namespace KMeansBoxQuery
open OAI.MetricKMedianRecovery
open BitMachine RationalLinearFeasibility Ellipsoid
open scoped BigOperators

/-- OpenAI's bit encoding of this integer system and its binary box bound. -/
def encoding (q : Question) := BinaryBoundedDecision.pack q.coeff q.rhs q.bound

def answer (q : Question) := boundedIntegerDecide q.coeff q.rhs q.bound

noncomputable def computation :
    Turing.TM2ComputableInPolyTime encoding (fun b : Bool => [b]) answer :=
  BinaryBoundedDecision.run_computes.reencode _ _ (fun q =>
    BinaryBoundedDecision.run_pack q.coeff q.rhs q.bound)

theorem finite_work_alphabet (k : computation.tm.K) : Finite (computation.tm.Γ k) := by
  change Finite Bool
  infer_instance

/-- The decision bit is true exactly when the k-means query has a rational witness. -/
theorem answer_correct (q : Question) : answer q = true ↔ q.HasWitness := by
  have realSpec := boundedIntegerDecide_correct q.coeff q.rhs q.bound
  constructor
  · intro yes
    obtain ⟨x,rows,box⟩ := realSpec.mp yes
    let row (i : Fin q.rows) : Row q.cols := ⟨fun j => (q.coeff i j : ℚ), (q.rhs i : ℚ)⟩
    have hr : ∀ r ∈ List.ofFn row, r.RealHolds x := by
      intro r hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      simpa [row,Row.RealHolds,Row.realValue] using rows i
    obtain ⟨y,hy⟩ := exactSolve_complete (List.ofFn row) q.bound ⟨x,hr,box⟩
    obtain ⟨hrows,hbox⟩ := exactSolve_some _ _ y hy
    exact ⟨y,fun i => hrows (row i) (List.mem_ofFn.mpr ⟨i,rfl⟩),hbox⟩
  · rintro ⟨x,rows,box⟩
    apply realSpec.mpr
    refine ⟨fun j => (x j : ℝ), ?_, ?_⟩
    · intro i
      simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] using
        (Rat.cast_le (K := ℝ)).mpr (rows i)
    · intro j
      simpa only [Rat.cast_abs,Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).mpr (box j)

#print axioms computation
#print axioms answer_correct
end KMeansBoxQuery
