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

end
end KMeansLP.GridEncoding
