import KRBlock00
import KRBlock01
import KRBlock11

namespace KReplay
theorem verified_kernel : KMeansKernel.remaining :=
  KMeansCentered.remaining_of_certified block00 block01 block11

#print axioms verified_kernel
end KReplay
