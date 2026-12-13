import KMeansBoxQuery
import OAI.Combinatorics.KMedianRecovery.Recovery.BoundedDecision
import OAI.Combinatorics.KMedianRecovery.Recovery.FacePoint

namespace KMeansBoxQuery
open OAI.MetricKMedianRecovery
open BitMachine RationalLinearFeasibility Ellipsoid
open scoped BigOperators

/-- OpenAI's bit encoding of this integer system and its binary box bound. -/
def encoding (q : Question) := BinaryBoundedDecision.pack q.coeff q.rhs q.bound

end KMeansBoxQuery
