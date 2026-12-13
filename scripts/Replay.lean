import Lean
import Lean.Replay
open Lean

/-! Re-check the final theorems in the Lean kernel from an empty environment.

Collects every constant reachable from the three final theorems (types, definition
bodies and proofs, inductive types with their constructors), rejects unsafe or partial
constants and any axiom other than `propext`, `Classical.choice` and `Quot.sound`,
then adds all of them to a fresh kernel environment. This re-checks Mathlib, the
vendored OpenAI library, the numerical kernel and the proof, about 210,000 constants.
It took several hours single-threaded on an Apple M-series laptop.

Run with `lake env lean --run scripts/Replay.lean` after `lake build`. -/

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `RandomizedMetricKMeansStatement}] {}
  let roots := [`KMeansHistory.randomized_metric_kmeans,
    `KMeansHistory.randomized_metric_kmeans_explicit,
    `KMeansHistory.randomized_metric_kmeans_legacy]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut reached : Std.HashMap Name ConstantInfo := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if reached.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"missing constant {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"unsafe or partial dependency {n}")
    if let .axiomInfo _ := ci then
      unless allowed.contains n do throw (IO.userError s!"unexpected axiom {n}")
    reached := reached.insert n ci
    for m in ci.getUsedConstantsAsSet do
      unless reached.contains m do pending := m :: pending
    if let .inductInfo i := ci then pending := i.all ++ i.ctors ++ pending
    if let .ctorInfo c := ci then pending := c.induct :: pending
    if let .recInfo r := ci then pending := r.all ++ pending
    if let .quotInfo _ := ci then pending := [`Eq, `Eq.refl] ++ pending
  IO.println s!"{reached.size} reachable constants; replaying into an empty environment"
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay reached
  for n in roots do
    let some (.thmInfo _) := fresh.find? n | throw (IO.userError s!"theorem {n} missing after replay")
    IO.println s!"kernel-checked from an empty environment: {n}"
