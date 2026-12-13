import BinaryOutput
import PhysicalSelection
import RationalAlgorithm

namespace KMeansHistory
open KMeansBudget KMeansPhysicalCopies
open scoped Classical
noncomputable section

theorem MetricInput.dimension_length (I : MetricInput) : I.n≤I.encode.length := by
  rw [metric_encoding]
  simp only [List.length_append,mask,List.length_ofFn]
  omega

end
end KMeansHistory
