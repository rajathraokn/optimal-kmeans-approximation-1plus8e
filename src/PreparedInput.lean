import PreparedAccuracy

namespace KMeansHistory
open KMeansPhysicalCopies
open scoped Classical
noncomputable section

/-- Only restricted grid construction is supplied by the caller. The outer
search and the analysis use the metric and finite sets of the actual input. -/
def MetricInput.GridBuilder (I : MetricInput) (E : FixedAccuracy ε) (L : Finset (Fin I.n) → Type*) :=
  letI : MetricSpace (Fin I.n) := I.space
  ∀ G, HardRestriction I.clients I.facilities I.k G →
    RestrictedGrid (L G) (Fin I.n) I.d I.clients G I.k (2^E.exponent) E.error

end
end KMeansHistory
