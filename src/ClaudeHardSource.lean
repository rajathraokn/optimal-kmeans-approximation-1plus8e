/-!
# The hard-restriction test on masks: toolchain-neutral definitions

Same-source file, checked with OpenAI's pinned Lean 4.34.1 and with the project's Lean 4.20.1.
It imports nothing beyond Lean's core library.

The sampler samples an answer to a query `G` only when `G` is a hard restriction,
`HardRestriction C F k G := G ⊆ F ∧ k < G.card ∧ ¬(C ⊆ G ∧ C.card ≤ k)` (`PreparedExact`). Otherwise
the answer is the empty set.

* `subsetMask a b`: every set bit of `a` is set in `b`. For masks of the same length, this is the
  inclusion of the sets.
* `countMask a`: the number of set bits.
* `hardMask k C F G`: the hard-restriction test on the client mask `C`, the facility mask `F` and
  the restriction mask `G` (`ClaudeHardBridge.hardMask_mask`).
* `emptyMask n`: the mask of the empty set of `n` points, the answer to a query that is not hard
  (`ClaudeHardBridge.emptyMask_eq`).
-/

namespace KMeansRuntime.Hard

/-- Every set bit of the first mask is set in the second. -/
def subsetMask : List Bool → List Bool → Bool
  | [], _ => true
  | x :: xs, [] => !x && subsetMask xs []
  | x :: xs, y :: ys => (!x || y) && subsetMask xs ys

/-- The number of set bits. -/
def countMask (a : List Bool) : Nat := a.count true

/-- The hard-restriction test on masks: `G ⊆ F`, `k < |G|`, and not both `C ⊆ G` and `|C| ≤ k`. -/
def hardMask (k : Nat) (C F G : List Bool) : Bool :=
  subsetMask G F && decide (k < countMask G) && !(subsetMask C G && decide (countMask C ≤ k))

/-- The mask of the empty set of `n` points. -/
def emptyMask (n : Nat) : List Bool := List.replicate n false

end KMeansRuntime.Hard
