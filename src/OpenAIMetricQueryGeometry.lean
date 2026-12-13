import OpenAIMetricRepresentatives
import OpenAIMetricGridPieces
import ClaudeHardWordBridge
import ClaudeFormatCompose

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansBoxQuery QueryInput QueryBridge KMeansRuntime.Hard KMeansRuntime.Format
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

/-- The actual word emitted by the restriction enumeration is accepted unchanged
by the machines extracted from the LP and the geometric preparation. -/
theorem word_queryCode (x : Instance) : x.word = queryCode x.I x.F := by
  unfold Instance.word restrictedInput queryCode
  rw [encode_tableOf,pairBits_eq]
  rfl

abbrev Instance.query (x : Instance) := queryCode x.I x.F

def fromQuery {β : Type} {eb : β → List Bool} {f : Instance → β}
    (m : PolyProgram Instance.word eb f) : PolyProgram Instance.query eb f := by
  have he : Instance.query = Instance.word := funext (fun x => (word_queryCode x).symm)
  rw [he]
  exact m

abbrev QueryGeometry := List PieceRow × (List ℚ × List Bool)

def queryGeometry (x : Instance) (h M : ℚ) : QueryGeometry :=
  (pieceList (x.view h), (floored (x.view h),SparseGraph.ListOperation.setView (x.repSet h M)))

def queryGeometryMachine (h M : ℚ) : PolyProgram Instance.query enc (fun x => queryGeometry x h M) :=
  fromQuery ((pieceProgram h).fanout (((preparationProgram h).comp floored_poly.program).fanout
    (representativeProgram h M)))

#print axioms queryGeometryMachine
end
end KMeansLP.GridEncoding
