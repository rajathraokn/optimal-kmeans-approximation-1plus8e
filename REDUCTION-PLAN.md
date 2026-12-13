# Plan: a shorter kernel-checked proof

Branch `reduce-proof-size`, started 13 December 2026 from `main` at `a099c80` (first cut from the earlier `b10d77d`, rebased when `main` was rewritten; the two differ only in `README.md` and `LICENSE`).

**Goal.** Make the Lean proof of `KMeansHistory.randomized_metric_kmeans` substantially shorter. Every change must keep the following true:

- The statement is unchanged. That covers `RandomizedMetricKMeansTarget`, `MetricInput`, `RationalSelection` and `ClaudeTargetRestatement`; these files are not edited.
- The axioms are exactly `propext`, `Classical.choice` and `Quot.sound`, checked with `lake env lean scripts/CheckAxioms.lean`.
- `vendor/OAI` is unmodified, checked with `python3 scripts/check_vendor.py`.
- There is no `sorry` and no `native_decide`.

## 1. Where the length is

### Measurement method

[`scripts/reduction/`](scripts/reduction/) holds the tools.

- `measure_sources.py` counts files, lines, `theorem`/`lemma` keywords and definition keywords per module. It also computes import reachability.
- `Measure.lean` loads the environment of `RandomizedMetricKMeansStatement`. It computes the constants reachable from the three final theorems, using the closure rule of `scripts/Replay.lean`: used constants plus the `all` and `ctors` fields of inductives. For every constant of a project module, it prints the module, kind, reachability, declaration range and type hash.
- `plan_delete.py` turns that output into a deletion plan. It is described in section 3.

### Starting point (`main`)

| Part | Files | Lines | Theorems | Definitions | Bytes |
|---|---:|---:|---:|---:|---:|
| `src/` (the proof) | 513 | 71,916 | 3,342 | 2,777 | 3.5 MB |
| `vendor/OAI/` (OpenAI's library, unmodified) | 478 | 60,956 | 3,785 | 3,858 | 2.8 MB |
| `kernel/generated/` (certificates) | 4,897 | 137,897 | 46,320 | 165 | 57.6 MB |
| `lakefile.toml` | 1 | 5,440 | | | |

**Imports.** Every file is reachable by imports from the final theorem, because the release was cut as an import closure. Reductions therefore have to work at the level of declarations.

**Reachable constants.** 210,772 constants are reachable from the three final theorems. Counted over source declarations, merging nested declarations such as `where` helpers and structure fields into their parent:

| Part | Declarations reached | Declarations not reached | Lines in unreached declarations | Modules with no reached declaration |
|---|---:|---:|---:|---:|
| `src/` | 5,057 | 1,223 | 13,431 | 61 |
| `vendor/OAI/` | 4,086 | 3,886 | 26,085 | 211 |
| `kernel/generated/` | 46,485 | 0 | 0 | 0 |

The kernel certificates are fully used. About a fifth of `src/` lines and over half of the declarations in `vendor/` are not needed by the final theorem.

**Subsystems in `src/`.** Grouped by file-name prefix:

| Subsystem | Files | Lines | Theorems |
|---|---:|---:|---:|
| `Claude*` runtime machines and bridges (Source/Bridge/Machine triples) | 59 | 21,926 | 1,030 |
| other analysis modules (no common prefix) | 114 | 14,905 | 615 |
| `OpenAIGrid*` grid-construction machines | 82 | 7,424 | 450 |
| `OpenAI*` other machine adapters | 62 | 4,980 | 228 |
| `Physical*` | 36 | 4,416 | 183 |
| `ClaudeParallel*` | 3 | 3,515 | 154 |
| `Replay*` (soundness of the kernel evaluator) | 9 | 2,940 | 178 |
| `Pivot*`, `Random*`, `LP*`, `OpenRandom*`, `Grid*`, `Kernel*` and smaller groups | 148 | 11,810 | 504 |

**Largest files.** `ClaudeParallelGridConstruction` (2,150 lines), `ClaudeSamplerBridge` (1,959), `ClaudeSamplerMachine` (1,777), `ClaudeFinishMachine` (1,709) and `ClaudeCentersMachine` (1,208).

**Longest proofs still in use.** These are targets for tactic shortening:

- `claude_far_plan` and `constructPlans_spec`: 229 lines each.
- `far_lp_estimate`: 180 lines.
- `claude_near_plan`: 172 lines.
- `replacement_candidate_using`: 141 lines.
- `stageATable_spec`: 137 lines.
- `near_lp_estimate`: 131 lines.
- `conditional_drift`: 122 lines.

**Duplicates.**

- **Same name in several modules.** 151 names are declared in more than one module, 110 of them touching `src/`. Almost all are equation lemmas (`f.eq_1`, `f.eq_def`) that Lean generates on demand in each module that unfolds `f`, so they are not source text. Only one source declaration is truly duplicated: `KMeansRuntime.Sampler.bits_length_eq_bitLength`, 10 lines, in both `ClaudeSamplerBridge` and `ClaudeSamplerMachine`. The generated equation lemmas are what make these two modules look mutually dependent in the parallel kernel check.
- **Same statement under different names.** 10 groups of reached theorems with identical types touch `src/`, giving 12 extra copies. All are short. Several re-prove an OAI lemma, for example `Centers.encode_append` and `WordList.encode_append`.

**Kernel certificates.**

- 4,631 leaf modules hold 45,862 `decide +kernel` theorems, one per subtree of the subdivision. There are also 165 hole modules and 96 slab-closing modules.
- The build takes about 13.6 CPU-hours (median 12 s per leaf module).
- Profiling `KRB00S00M001` gives 17.5 s wall time, of which 14 s is kernel type checking. Parsing and elaboration are negligible, and loading the imports takes under 1 s. **The cost is the kernel evaluating `acceptsN`**, so it can only drop through fewer boxes or a cheaper evaluator, not through repackaging.
- 34 `src/` modules form the kernel's import closure (`ReplayCore`, `ReplayTree` and the `Kernel*`, `Clock*`, `Gap`, `Leaf` modules they import). Editing any of them rebuilds all 4,897 shards.

**Vendor.** 211 of the 478 vendored modules contain no reachable declaration. 267 vendored modules own reachable constants, and their imports alone reach all 478 files, so no file can be dropped without editing vendored files, which is not allowed. See item V below.

## 2. Candidate reductions, ranked

The saving is measured, or estimated where marked ≈. Risk is the chance that the change breaks the build or needs proof work, not a risk to soundness: the kernel checks every result either way.

| # | Reduction | Saving | Risk | Effort | Status |
|---|---|---|---|---|---|
| A | Delete `src/` declarations unreachable from the final theorems, and modules left empty (outside the frozen modules) | 14,604 lines, 52 files, 679 theorems, 299 definitions | low | low (scripted) | **done**, commit `9ac6b63` |
| B | Delete per-file `#print axioms` lines and `run_cmd` axiom-check blocks; `scripts/CheckAxioms.lean` on the final theorems covers every reachable constant | 1,318 lines (1,080 `#print axioms`, 84 lines of check blocks, 154 adjacent blank lines) | none | low | **done** |
| C | Same as A and B inside the 34 kernel-closure modules | ≈1,050 lines (1,003 unreached, 50 `#print axioms`) | low | low, but rebuilds all shards (≈14 CPU-h) | planned; bundle with K |
| K | Cheaper kernel evaluator: profile `acceptsN` under kernel reduction and remove repeated work (e.g. recomputed enclosures, `List` traversals, unary recursion on large `Nat`) | ≈2–5× less certificate build time (≈7–10 CPU-h) | medium (schedule); none for soundness | medium; every attempt needs a full shard rebuild | planned |
| K2 | Fewer boxes: tighter per-box enclosure (higher-order jets, which `ReplayJet` already supports) or coarser subdivision where the inequality has slack | ≈ proportional to boxes removed: bytes, lines and CPU-hours of `kernel/generated` | medium | high: needs the C++ subdivision search, which is not in the release | planned; needs the development tree |
| K3 | Analytic proof of the 2-D inequality (`KMeansKernel.remaining`) to replace the certificates | all of `kernel/generated` (138k lines, 58 MB, ≈14 CPU-h) plus ≈3k lines of `Replay*` | high (research) | high | open question |
| K4 | Put the kernel modules under one namespace directory (`KR/…`) so the lakefile can use `globs` instead of 5,358 explicit roots | ≈5,350 `lakefile.toml` lines | low | low, but renames every shard; bundle with K | planned |
| G | Merge the `Claude*` Source/Bridge/Machine triples. They existed so that one definition could be compiled on two toolchains; with one toolchain, the bridge restatements and the duplicated helper lemmas can go | ≈3–5k lines of the 15.7k remaining in `Claude*` | medium | high | planned; first pilot `ClaudeSampler*` (also removes the module cycle in the parallel check) |
| H | Replace hand-built machines with OAI's vendored constructions where OAI already has the combinator (e.g. list folds, lookups and pair encodings re-proved in `ClaudeFinishMachine` and `ClaudeCentersMachine`) | ≈1–4k lines | medium | high: needs a per-machine survey | planned; survey first |
| T | Shorten long proofs with Mathlib automation (`grind`, `omega`, `positivity`, `fun_prop`, `gcongr`, `bound`, `simp` sets), longest proofs first | ≈10–30% of the touched proofs (top 25 proofs: ≈3k lines) | low per edit | medium; each edit rebuilds its dependents | planned |
| D | Re-use OAI lemmas for the 12 statement-level duplicates, and remove the one duplicated declaration | <100 lines | low | low | planned (small) |
| R | The 198 remaining unreached lines outside the frozen modules are kept only because a tactic argument names them (e.g. `simp [foo]` where `foo` is not used). Drop the argument, then the lemma | 198 lines | low | low | planned (small) |
| V | Vendor: 211 vendored modules hold no reachable declaration (26k lines), but none can be dropped whole. The 267 vendored modules that own reachable constants import all 478 files between them. A smaller vendor tree would mean editing vendored imports | 0 files without editing `vendor/` | — | — | **measured, not possible** under the "unmodified" rule |

**Frozen in this round.** Two groups of files are not edited:

- The statement files and the final modules: `RandomizedMetricKMeansTarget`, `MetricInput`, `RationalSelection`, `ClaudeTargetRestatement`, `RandomizedMetricKMeansProof` and `RandomizedMetricKMeansStatement`.
- The 34 kernel-closure modules, to avoid an hours-long rebuild of all shards for small savings.

The list is in `scripts/reduction/frozen.txt`.

## 3. Done in this round

### A. Unreachable declarations (commit `9ac6b63`)

`plan_delete.py` selects a declaration for deletion when all of the following hold:

1. **Not reachable.** Neither the declaration nor any constant under its name, such as `foo.eq_1`, `foo._proof_1` or `Foo.mk`, is reachable from the three final theorems.
2. **Not frozen.** It is in a `src/` module outside the frozen list.
3. **A real declaration.** Its source text begins with a declaration keyword (`theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `instance`, `class` or `opaque`), never syntax, macros or notation.
4. **Not referenced by kept code.** No declaration that is kept refers to it, according to the `.ilean` reference tables. Those tables also record references from tactic blocks, such as `simp [foo]` or `rw [foo]`, which leave no trace in the proof term. The check is iterated to a fixed point. References from `#print axioms` and `attribute` lines do not count; those lines are removed with the declaration.

The script also:

- **Removes emptied modules.** It deletes modules left with no declaration. Each importer imports the deleted module's imports instead, so the transitive import closure of the kept modules is unchanged apart from the deleted files.
- **Fixes up references.** It removes `open … in` / `set_option … in` prefixes of deleted declarations. It also removes the deleted names from the quoted-name lists of in-file axiom checks; the first run needed this fix by hand.

`scripts/Independent.lean`, the independent audit, uses 36 project constants. None was deleted, and the file still compiles, with its three audit theorems on the standard axioms. The script takes the audit's references as an extra keep list.

Deleted modules include:

- the earlier pipeline `VerifiedRandomizedKMeans`, `RandomizedInput`, `RandomizedMeter`, `RandomRoundWork` and `RandomizedWork`, superseded by `RandomizedMetricKMeansProof`;
- 22 of the 27 `OpenRandom*` width lemmas;
- `ClaudeTicketBitWork`, `ClaudeTicketTableWork`, `ClaudeRuntimeCompose` and `ClaudeAnswerCompose`;
- `OpenAIKMeansLP`, `LPOracleSolve` and `LPFeasibilityMargin`.

### B. Per-file axiom printouts

Removed `#print axioms` lines and `run_cmd … collectAxioms` blocks from every non-frozen `src/` module. They add no guarantee beyond the axiom check of the final theorems, which covers every constant those theorems reach. Removing them also leaves the build log uncluttered. The final theorems keep their `#print axioms` in `RandomizedMetricKMeansStatement.lean`, and `scripts/CheckAxioms.lean` is unchanged.

### Result

Before is `main` (`a099c80`; its `src/`, `kernel/`, `vendor/` and lakefile are identical to `b10d77d`). After is this branch with A and B.

| `src/` | Before | After A | After A+B | Change |
|---|---:|---:|---:|---:|
| Files | 513 | 461 | 461 | −52 (−10.1%) |
| Lines | 71,916 | 57,312 | 55,994 | −15,922 (−22.1%) |
| Theorems (`theorem`/`lemma` keywords) | 3,342 | 2,663 | 2,663 | −679 (−20.3%) |
| Definitions (`def`, `abbrev`, `structure`, `inductive`, `instance`, `class` keywords) | 2,777 | 2,478 | 2,478 | −299 (−10.8%) |
| Bytes | 3.48 MB | 2.70 MB | 2.67 MB | −0.81 MB (−23.3%) |

**Other parts.**

- `lakefile.toml`: 5,440 → 5,388 lines.
- `vendor/OAI/` and `kernel/generated/`: unchanged (478 files and 60,956 lines; 4,897 files and 137,897 lines).
- **Whole repository:** 276,780 → 260,806 lines of Lean source and lakefile (excluding the new `scripts/reduction/`), a 5.8% drop. Within that, the proof proper (`src/`) shrank by 22%.

**Build time.** These are summed per-module times from the Lake logs. Other builds were running on the machine at the same time, so the numbers are approximate.

- Non-frozen `src/` modules: about 4.98 h before and 4.56 h after, a drop of about 8%. Of the 0.42 h saved, 0.33 h is the 52 deleted modules.
- The certificate shards were not rebuilt (0 of 4,897) and stay at about 13.6 CPU-hours.
- The full build is therefore still about 15 CPU-hours. Only the kernel items K, K2 and K3 can change that materially.

**Checks on the branch.** All run on this branch after the last build.

- `lake build`: success, 14,760 jobs.
- `lake env lean scripts/CheckAxioms.lean`: each of the three final theorems depends on exactly `[propext, Classical.choice, Quot.sound]`.
- `python3 scripts/check_vendor.py`: 478 vendored files, 0 differ, 0 missing.
- No occurrence of `sorry` or `native_decide` in `src/` or `kernel/generated/`.
- `scripts/Independent.lean` compiles, and its three audit theorems use the standard axioms.
- `git diff a099c80` is empty for the statement files, the final theorem files, the 34 kernel-closure modules, `kernel/` and `vendor/`.

The parallel kernel replay (`scripts/parallel-check/`) has not been re-run on this branch. Its README describes `ClaudeSamplerBridge` and `ClaudeSamplerMachine` being checked as one unit. That unit still applies, because the shared generated equation lemmas remain.

**What remains unreachable.**

- 198 lines outside the frozen modules (item R).
- 1,003 lines in the frozen kernel-closure modules (item C).
- 26,085 lines in vendored declarations (item V, not removable).

Module comments in edited files may still mention deleted lemmas. They describe the original development and do not affect the proof. Cleaning them up belongs with items G and T, which rewrite those modules anyway.

## 4. What remains, in order

1. **R and D** (small, low risk): finish the dead code outside the frozen modules and remove the duplicates. About 300 lines.
2. **T**: tactic shortening of the 25 longest proofs, then the next tier. Each batch is one commit with before/after line counts and a full build.
3. **G pilot on `ClaudeSampler*`**: merge `ClaudeSamplerSource`, `ClaudeSamplerBridge` and `ClaudeSamplerMachine` into one module chain. This measures the real saving of G before committing to the other triples (`Centers`, `CentersPass`, `Finish`, `Guess`, `Hard`, `Threshold`, `Ticket`, `Branch`).
4. **H survey**: for each `Claude*Machine`, list the OAI combinators that already exist and estimate the saving per machine.
5. **One kernel round, combining C, K and K4**, so that the 14 CPU-hour shard rebuild happens once:
   - profile `acceptsN` under `#reduce`/kernel and optimize `ReplayCore`;
   - prune the kernel-closure modules;
   - move the shards under `KR/` and switch the lakefile to `globs`;
   - regenerate with `kernel/generator/replay_kernel.py`, whose paths must first be pointed at this checkout;
   - rebuild with `LEAN_NUM_THREADS` ≤ 6;
   - re-run the parallel kernel check.
6. **K2 and K3** need the C++ search from the development tree, or a mathematical argument. Treat them as separate research tasks.
7. **V** is closed: no vendored file can be dropped without editing vendored files.

## 5. Reproducing the measurements

From the repository root, after `lake build`:

```sh
lake env lean -s65536 --run scripts/reduction/Measure.lean > constants.tsv
python3 scripts/reduction/measure_sources.py . sources.json
python3 scripts/reduction/plan_delete.py . constants.tsv sources.json scripts/reduction/frozen.txt --keepfile keep.txt          # dry run
python3 scripts/reduction/plan_delete.py . constants.tsv sources.json scripts/reduction/frozen.txt --keepfile keep.txt --apply  # edit src/ and lakefile.toml
```

`keep.txt` lists constants that must survive, such as the constants `scripts/Independent.lean` uses. Get them from its `.ilean` file: `lake env lean -i Independent.ilean scripts/Independent.lean`. Then build, and run the checks in the README.
