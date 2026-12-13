import SignedRounding

namespace KMeansSignedGrid
open KMeansLinkedGrid KMeansStageA KMeansBundleClosing KMeansChordObjective
variable [LinearOrder ι]
open scoped BigOperators

def normalizedPlan (E : Finset ι) (u q : Point ι) (b : Quadratic ι) (ts : List (Term ι)) :=
  let box := width (weight u) q
  rounded (aggregate box b ts) (plusSet E u) (freeSet E u) (minusSet E u) box (start (weight u) q)

omit [LinearOrder ι] in
theorem weight_pos (u : Point ι) (i : ι) : 0<weight u i := by
  dsimp [weight]; split <;> rename_i h <;> linarith

end KMeansSignedGrid
