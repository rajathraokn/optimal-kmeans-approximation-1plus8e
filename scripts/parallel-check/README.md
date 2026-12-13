# Parallel per-module kernel check

`../Replay.lean` re-checks the proof by replaying every constant into an empty kernel environment, one after another. It runs on a single core and takes many hours.

This directory has a faster alternative. Each module is re-checked by the kernel on its own, and several modules can be checked in parallel. At the end, the script checks that the modules can be put in an order where each one depends only on modules before it.

## Method

**Lean's own library.** The constants from Init, Std, Lean and Lake are replayed from an empty environment. Each one is compared field by field with the stored version.

**Every other module.** Each other module that the three final theorems depend on is checked in four steps:

1. Every constant of the module is renamed under a fresh root, `_kmchk`.
2. The renamed constants are replayed with `Kernel.Environment.replay` into the full environment, so that only the module's dependencies are trusted at this step.
3. Each replayed constant is compared field by field with the stored version.
4. The modules whose stored constants were used are recorded as dependency edges.

**Ordering.** The result is sound if those edges form an acyclic graph.

Lean 4.34 accepts identical duplicate theorems declared in sibling modules. Two such modules can each appear to use the other. In this proof, that happens for `ClaudeSamplerBridge` and `ClaudeSamplerMachine`. Such modules are checked together as one unit: send the worker the line `i,j`, which calls `checkUnit`. `contract.py` then merges them into a single node and checks the graph again.

**Self-tests.** `PCheck.lean selftest <Module>` plants errors and confirms that each is rejected. The errors are a swapped proof, a `True.intro` proof, a forward reference, and altered constructor, recursor and inductive metadata.

## How to run

Run these from the repository root after `lake build`.

1. Write the plan:

   ```sh
   lake env lean -s65536 --run scripts/parallel-check/PCheck.lean plan | grep -E '^(REACHED|DUP|MOD)' > scripts/parallel-check/plan2.tsv
   ```

2. Run the check with 5 workers. Each worker needs about 6–7 GB of memory while it loads the environment.

   ```sh
   lake env python3 scripts/parallel-check/parallel_check.py 5
   ```

   It prints `ALL CHECKED` or `NOT COMPLETE`.

3. If step 2 reports a cycle between modules with duplicate declarations, check those modules as one unit. Take their indices from `plan2.tsv`. The worker's output line starting with `OK` goes in `unit.tsv`.

   ```sh
   printf '16588,11406\nEXIT\n' | lake env lean -s65536 --run scripts/parallel-check/PCheck.lean worker | grep '^OK' > scripts/parallel-check/unit.tsv
   ```

   Then check the merged graph:

   ```sh
   python3 scripts/parallel-check/contract.py scripts/parallel-check/find_cycle.py scripts/parallel-check/results2.tsv scripts/parallel-check/unit.tsv scripts/parallel-check/plan2.tsv
   ```

   It must print `cycle None`. The module indices depend on the build, so use the indices from your own `plan2.tsv`.

## Result, 12 December 2026

The check ran with Lean 4.34.1 and Mathlib `d13f23b`, with 5 workers, in 3.8 hours.

- **Constants:** 210,773 checked. That is the 210,769 constants reachable from the three final theorems plus 4 that the kernel treats specially.
- **Lean's own library:** 7,853 of 7,853 constants OK.
- **Other modules:** 7,383 of 7,383 OK, holding 202,920 constants.
- **Unit check:** the two sampler modules, 205 constants, passed when checked together.
- **Dependency graph:** after merging those two modules into one node, it has 7,382 nodes, 87,563 edges and no cycle.

## What this trusts

This check trusts slightly more than a single replay from an empty environment. It also trusts that `importModules` loaded the stored constants faithfully. The field-by-field comparison and the self-tests cover the renaming step.
