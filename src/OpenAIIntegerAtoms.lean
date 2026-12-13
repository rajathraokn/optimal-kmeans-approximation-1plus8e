import OpenAISparseGraphInput
import OAI.Combinatorics.KMedian.Sparse.SparseIntegerLaw

namespace KMeansPhysicalCopies
open KMeansSupport OAI.MetricKMedian

def integerLawAtoms {X : Type} (μ : SparseIntegerLaw X) : Law X :=
  List.ofFn fun a : Fin μ.length => (μ.law.rational.weight a, μ.states[a.val])

theorem integerLawAtoms_mean {X : Type} (μ : SparseIntegerLaw X) (f : X → ℚ) :
    mean (integerLawAtoms μ) f = μ.moment f := by
  simp only [mean, integerLawAtoms, List.map_ofFn, Function.comp_def, SparseIntegerLaw.moment,
    List.sum_ofFn]

theorem integerLawAtoms_valid {X : Type} (μ : SparseIntegerLaw X) : IsLaw (integerLawAtoms μ) := by
  constructor
  · intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact μ.law.rational.nonneg i
  · simpa only [integerLawAtoms,List.map_ofFn,Function.comp_def,List.sum_ofFn] using μ.law.rational.total

#print axioms integerLawAtoms_valid
#print axioms integerLawAtoms_mean
end KMeansPhysicalCopies
