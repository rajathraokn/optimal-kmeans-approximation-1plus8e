import ClaudeHardSource
import ClaudeWordFormat

/-!
# The hard test and the empty answer on a query code: toolchain-neutral readers

Same-source file, checked with OpenAI's pinned Lean 4.34.1 and with the project's Lean 4.20.1.
It imports only `ClaudeHardSource` and `ClaudeWordFormat`.

The sampler applies its hard test and its empty answer to the query code
`pairWord e (mask G)` of a restriction `G`, where `e` is the instance word
(`MetricInput.encode`, which is `Table.encode` of `ClaudeQueryInput`: framed `n` and `k`, the
client and facility masks, then the distances). The machines of `ClaudeHardMachine`
(Lean 4.34.1) compute `hardOf` and `easyOf`, which are written with OpenAI's readers. The copies
below use only the word format of `ClaudeWordFormat`, so a run function can name them on both
toolchains.

* `bitsValue`: OpenAI's `BinaryArithmetic.value` (little-endian binary digits).
* `takeWord`, `dropWord`: OpenAI's `UnaryTake.takeWords` and `UnaryTake.dropWords` (the latter is
  also `dropWords` of `ClaudeFieldLib`, which the hard machine uses).
* `metricWord`, `restrictionWord`, `bodyWord`, `budgetWord`, `clientWord`, `facilityWord`: the
  readers `metricOf`, `facMaskOf`, `bodyOf`, `kOf`, `clientMaskOf`, `facilitiesOf` of
  `ClaudeFieldContext` and `ClaudeHardMachine`.
* `hardWord`, `easyWord`: `hardOf` and `easyOf` with these readers.

`ClaudeHardCompose` (Lean 4.34.1) proves `hardOf = hardWord` and `easyOf = easyWord`, so the hard
machines compute these functions. `ClaudeHardWordBridge` (Lean 4.20.1) proves that `hardWord`
decides `HardRestriction` and that `easyWord` is the mask of the empty set on the query code of
every instance and restriction.
-/

namespace KMeansRuntime.Hard
open KMeansRuntime.Format

/-- OpenAI's `BinaryArithmetic.value`: the number with these little-endian binary digits. -/
def bitsValue : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsValue bs

/-- OpenAI's `UnaryTake.takeWords`: on the pair of `x` and `y`, the first `|x|` bits of `y`. -/
def takeWord (p : List Bool) : List Bool := (restWord p).take (firstWord p).length

/-- OpenAI's `UnaryTake.dropWords` and `ClaudeFieldLib`'s `dropWords`: on the pair of `x` and `y`,
`y` without its first `|x|` bits. -/
def dropWord (p : List Bool) : List Bool := (restWord p).drop (firstWord p).length

/-- The instance word of a query code. -/
def metricWord (w : List Bool) : List Bool := firstWord w

/-- The restriction mask of a query code. -/
def restrictionWord (w : List Bool) : List Bool := restWord w

/-- The instance word after its framed `n` and `k`: the masks, then the distances. -/
def bodyWord (w : List Bool) : List Bool := restWord (restWord (metricWord w))

/-- The budget `k` of the instance, in binary. -/
def budgetWord (w : List Bool) : List Bool := firstWord (restWord (metricWord w))

/-- The client mask: the first `n` bits of the body, `n` being the length of the restriction
mask. -/
def clientWord (w : List Bool) : List Bool :=
  takeWord (pairWord (restrictionWord w) (bodyWord w))

/-- The facility mask: the next `n` bits of the body. -/
def facilityWord (w : List Bool) : List Bool :=
  takeWord (pairWord (restrictionWord w) (dropWord (pairWord (restrictionWord w) (bodyWord w))))

/-- The hard test on a query code: `hardMask` of the budget, the client mask, the facility mask
and the restriction mask. -/
def hardWord (w : List Bool) : Bool :=
  hardMask (bitsValue (budgetWord w)) (clientWord w) (facilityWord w) (restrictionWord w)

/-- The empty answer on a query code: the empty mask of the length of the restriction mask. -/
def easyWord (w : List Bool) : List Bool := emptyMask (restrictionWord w).length

#print axioms bitsValue
#print axioms takeWord
#print axioms dropWord
#print axioms hardWord
#print axioms easyWord

end KMeansRuntime.Hard
