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
| C | Same as A and B inside the 34 kernel-closure modules | 1,110 lines: 114 declarations and 3 whole modules (`Leaf`, `Natural`, `TreeData`), plus 24 `#print axioms` lines | low | low, but rebuilds all certificates | **done** (kernel round) |
| K | Cheaper kernel evaluator: profile `acceptsN` under kernel reduction and remove repeated work (e.g. recomputed enclosures, `List` traversals, unary recursion on large `Nat`) | ≈2–5× less certificate build time (≈7–10 CPU-h) | medium (schedule); none for soundness | medium; every attempt needs a full shard rebuild | planned |
| K2 | Fewer boxes: tighter per-box enclosure (higher-order jets, which `ReplayJet` already supports) or coarser subdivision where the inequality has slack | ≈ proportional to boxes removed: bytes, lines and CPU-hours of `kernel/generated` | medium | high: needs the C++ subdivision search, which is not in the release | planned; needs the development tree |
| K3 | Analytic proof of the 2-D inequality (`KMeansKernel.remaining`) to replace the certificates | all of `kernel/generated` (138k lines, 58 MB, ≈14 CPU-h) plus ≈3k lines of `Replay*` | high (research) | high | open question |
| K4 | Put the kernel modules under one directory so the lakefile can use `globs` instead of explicit roots | after S only 266 kernel roots remain | — | — | **dropped**: S removed most of the roots |
| G | Merge the `Claude*` Source/Bridge/Machine triples. They existed so that one definition could be compiled on two toolchains; with one toolchain, the bridge restatements and the duplicated helper lemmas can go | revised down to ≈1–2k lines: the duplicate screen found only ≈200 lines of same-statement copies in all of `src/`, and the machine files are already written with combinators | medium | high | planned; first pilot `ClaudeSampler*` (also removes the module cycle in the parallel check) |
| H | Replace hand-built machines with OAI's vendored constructions where OAI already has the combinator (e.g. list folds, lookups and pair encodings re-proved in `ClaudeFinishMachine` and `ClaudeCentersMachine`) | ≈1–4k lines | medium | high: needs a per-machine survey | planned; survey first |
| T | Shorten long proofs with Mathlib automation. A screen tried `omega`, `simp_all`, `norm_num`, `linarith`, `positivity`, `grind` and `aesop` as the whole proof of each of the 1,893 reachable theorems of 4–60 lines: 26 closed, 24 of them saving lines | 73 lines done; the rest needs hand work per proof (automation for part of a proof) | low per edit | medium; each edit rebuilds its dependents | **one-tactic pass done**; hand pass open |
| D | Remove theorems whose stored type equals another one's, keeping the upstream copy | 20 theorems; the other ≈15 groups would need an import that makes a cycle, or lie in frozen modules | low | low | **done** |
| R | The 198 remaining unreached lines outside the frozen modules: mostly the `#eval`/`run_cmd` execution checks at the end of `ClaudeParallelGridConstruction` and the definitions only they used | 180 lines | low | low | **done**; the rest is named by the frozen `MetricInput` |
| S | Inline the 4,631 leaf certificate modules (`KRB…M…`, ten theorems each) into their single importer, an H or Close module (`kernel/generator/merge_shards.py`). Theorems and proofs are unchanged; only the file they are checked in changes | ≈4,630 files, ≈37k lines of per-file boilerplate, ≈4,630 lakefile lines, and one Lean process start per file | none | low, but rebuilds all shards (≈14 CPU-h). Tested on the largest parent (40 leaves, 403 theorems): checks in 549 s at 3.7 GB peak memory, so at most 4–5 such files in parallel | **done** (kernel round) |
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

### Round 2: R, D and T (commit `3019945`, local)

- **R.** Removed the execution checks (`#eval`/`run_cmd`) at the end of `ClaudeParallelGridConstruction` and the 13 definitions that only they used, then 2 lemmas left unreachable.
- **D.** `scripts/reduction/dedup.py` deletes 20 theorems whose stored type is identical to another theorem's. It keeps the copy in the upstream module, rewrites the uses (positions from the `.ilean` files) and adds an import where needed. Two uses needed a hand fix, because the copies name or order their arguments differently.
- **T.** A screen (one tactic as the whole proof, 20,000 heartbeats, proofs with `sorry` or `ofReduceBool` rejected) found 26 hits among 1,893 theorems. `scripts/reduction/apply_tactics.py` applied the 24 that save lines, and all compiled in place.

| `src/` | After A+B | After round 2 | Change from `main` |
|---|---:|---:|---:|
| Files | 461 | 461 | −52 (−10.1%) |
| Lines | 55,994 | 55,611 | −16,305 (−22.7%) |
| Theorems | 2,663 | 2,641 | −701 (−21.0%) |
| Definitions | 2,478 | 2,463 | −314 (−11.3%) |
| Bytes | 2.67 MB | 2.65 MB | −0.83 MB (−23.9%) |

Whole repository: 260,806 → 260,423 lines. Build time was not re-measured. The checks listed above all pass again after round 2: full build of 14,760 jobs, axioms, vendor, no `sorry`/`native_decide`, `Independent.lean`, frozen files unchanged.

### Kernel round: C and S (local commit)

- **C.** `plan_delete.py`, run with only the six statement and final-theorem files frozen, removed 117 unreachable top-level declarations (3 of them instances, restored below) and 3 whole modules from the kernel closure; 24 per-file `#print axioms` lines went as well. One fix was needed: the planner had deleted the `Box` arithmetic instances. An unreachable definition (`KMeansCentered.slots`) must stay because a reachable constant shares its auxiliary proof `slots._proof_1`, and it uses those instances through `+`, `-` and `*`, which the `.ilean` references do not record. The instances are restored, and the planner now never deletes an instance.
- **S.** `kernel/generator/merge_shards.py` moved the theorems of the 4,631 leaf certificate modules into the module that imported each of them. The sorted list of `theorem` lines is byte-identical before and after (same SHA-1); only the file each theorem is checked in changed.

| | Before (round 2) | After | Change from `main` |
|---|---:|---:|---:|
| `src/` files | 461 | 458 | −55 (−10.7%) |
| `src/` lines | 55,611 | 54,500 | −17,416 (−24.2%) |
| `src/` theorems | 2,641 | 2,566 | −776 (−23.2%) |
| `src/` definitions | 2,463 | 2,424 | −353 (−12.7%) |
| `src/` bytes | 2.65 MB | 2.60 MB | −0.88 MB (−25.3%) |
| `kernel/generated/` files | 4,897 | 266 | −4,631 (−94.6%) |
| `kernel/generated/` lines | 137,897 | 96,458 | −41,439 (−30.1%) |
| `kernel/generated/` certificate theorems | 46,320 | 46,320 | 0 |
| `lakefile.toml` lines | 5,388 | 754 | −4,686 (−86.1%) |
| Whole repository (Lean source and lakefile) | 260,423 | 213,239 | −63,541 (−23.0%) |

**Build.** A full rebuild (10,126 jobs, all certificates and the 209 `src/` modules downstream of the kernel closure) took 8.5 h of wall time at `LEAN_NUM_THREADS=3`, with 18.3 CPU-hours user and 2.3 CPU-hours system time. Another session's 5-worker parallel kernel check ran on the same machine the whole time, so these numbers are not comparable with the 13.6 CPU-hour baseline, which was measured separately; no clean before/after build time exists. The one uncontended measurement is the largest merged module: 549 s and 3.7 GB for 403 theorems, where its 40 former leaf modules took about 17.5 s each (≈700 s). The largest single process of the full build peaked at 8.7 GB resident memory; which module that was is not recorded.

**Checks after the kernel round.** `lake build` succeeds and is up to date; the three final theorems depend on exactly `[propext, Classical.choice, Quot.sound]`; `check_vendor.py` reports 478 files, 0 differ; no `sorry` or `native_decide`; `scripts/Independent.lean` compiles; the statement files, the final-theorem files and `vendor/` are unchanged from `a099c80`. `scripts/Replay.lean` and the parallel kernel check were not re-run on this branch.

## 4. What remains, in order

1. **R and D**: done in round 2.
2. **T by hand**: the longest proofs, where automation can replace part of a proof but not all of it. Each batch is one commit with before/after line counts and a full build.
3. **G pilot on `ClaudeSampler*`**: merge `ClaudeSamplerSource`, `ClaudeSamplerBridge` and `ClaudeSamplerMachine` into one module chain. This measures the real saving of G before committing to the other triples (`Centers`, `CentersPass`, `Finish`, `Guess`, `Hard`, `Threshold`, `Ticket`, `Branch`).
4. **H survey**: for each `Claude*Machine`, list the OAI combinators that already exist and estimate the saving per machine.
5. **K: cheaper evaluator.** Profile `acceptsN` under kernel reduction and optimize `ReplayCore`. Every attempt rebuilds all certificates (8.5 h wall at 3 threads on a shared machine), so measure on one merged module first. C, S and K4 are done or dropped.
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
