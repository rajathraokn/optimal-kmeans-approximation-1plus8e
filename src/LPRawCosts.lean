import LPSettlement
import RawCosts

namespace KMeansLP
open KMeansHistory KMeansLinkedGrid KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces
open KMeansChordObjective KMeansSignedGrid KMeansStageA KMeansClipHandoff
open scoped BigOperators
variable {X : Type*} [LinearOrder X]
local notation "I" => Id (KMeansNearestPieces.Label X) X

end KMeansLP
