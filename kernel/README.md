# Numerical kernel

One step of the approximation proof is a numerical inequality over a two-dimensional box. An untrusted C++ subdivision search splits the box into small sub-boxes and records the subdivision as trees ([trees/](trees/), 96 files). [generator/replay_kernel.py](generator/replay_kernel.py) cuts each tree into subtrees. Each subtree becomes one theorem of the form

```lean
theorem krB_S_k : acceptsN e f <box> [<token codes>] = true := by decide +kernel
```

The script also writes closing modules that combine these theorems into `KReplay.verified_kernel : KMeansKernel.remaining`, through soundness theorems proved in `src/` (`ReplayCore`, `ReplayTree` and the modules they import).

[generated/](generated/) holds the script's output, committed so that `lake build` needs no generation step. The script writes one module per ten subtree theorems, each imported by exactly one chunk or slab module. [generator/merge_shards.py](generator/merge_shards.py) then moved those theorems, unchanged, into the module that imported them, which leaves 266 modules. The trees, the script and the cut boundaries are not trusted. Only the Lean kernel's checks of the closing theorems matter.

The generator is included for provenance only. Its paths refer to the development tree, so it does not run from this checkout, and the C++ subdivision search is not included. Neither is needed to build or check the proof.

Building these modules took about 13.6 CPU-hours when each held ten theorems; the merged modules have not been timed on an idle machine. The largest module checks in about 9 minutes and uses about 4 GB of memory; a full build of the repository peaked at 8.7 GB for a single process.
