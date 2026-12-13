# Adversarial review of randomized metric k-means

12 December 2026 · Lean 4.34.1 · Mathlib d13f23b

The target under review is `KMeansHistory.randomized_metric_kmeans`. I found no counterexample to the randomized theorem in the checks below. These checks cover a fixed positive ε, rational finite metrics and distinct eligible centers. They do not establish hardness or a deterministic statement.

## Additional Lean checks

Run `lake env lean -DwarningAsError=true -DmaxHeartbeats=600000 scripts/Independent.lean` in the built release.

- `KMeansAudit.audit` produces one polynomial bound in the original encoded instance length by composing the machine's time polynomial with the frame and random-bit length. It asserts an actual bounded iteration of the same TM2 step function from the input configuration to the output configuration for every seed. The good seed set is nonempty and has at least two thirds of the entire Boolean cube, whose size is written as 2 raised to the bit budget. Membership is equivalent to nonempty output.
- `KMeansAudit.Solution` requires the output to equal the entire bit mask of exactly k eligible centers. It compares an explicit assignment of clients to those centers against every assignment to any eligible set of at most k centers. This independent formulation avoids relying on the definition of rationalCost in the conclusion. The proof uses the input capacity to enlarge smaller comparison sets.
- `KMeansAudit.zero_opt` proves that every successful mask contains every client whenever any eligible k-set costs zero. An empty set costs zero by convention in the library. It is excluded from successful outputs because k is positive.
- `KMeansAudit.input_injective` proves injectivity for the full input encoding, including rational distances, client and facility masks and k. `KMeansAudit.joint_injective` rules out collisions for framed instances and seeds with the same bit budget. Unframing recovers the instance bytes and seed suffix separately.

## Exhaustive small instances

Run `python3 scripts/stress.py` with Python 3.10 or later. This checks an independent model of the definitions, without running the existential Lean machine. It enumerates all metrics on one through four labeled points with off-diagonal distances in {1/2, 1, 3/2}, every client and eligible facility subset and every valid k. Costs are scaled by four for exact integer comparisons. Nearest-center cost agreed with the minimum over explicit assignments in every test. No input encoding collision occurred. The Lean injectivity proof covers arbitrary metric inputs.

## Notes

The 478 vendored OpenAI files match upstream (`scripts/check_vendor.py`). The ten textual occurrences of “axiom” in the sources are diagnostics in existing checks.

Clients form a set. Repeated or weighted clients cannot be encoded as co-located copies, because `MetricInput` requires that two labels at distance zero are equal. Failure returns the empty word, with probability at most one third. The theorem makes no claim that a single polynomial works uniformly in ε.

The release defaults allow warnings. Strict compilation of RationalSelection fails on the deprecated dif_pos lemma. MetricInput has linter warnings. These are build hygiene issues. They do not change the theorem. The new checks were run using the pinned compiler and compiled dependencies. They do not certify a cold build of all modules. The kernel replays (`scripts/Replay.lean`, `scripts/parallel-check/`) are separate checks and are not part of this verdict.

## Results

I compiled the following 11 modules from the release sources using a fresh output directory and cached dependencies. I ran the shipped CheckAxioms.lean on the newly compiled theorem files, then compiled Independent.lean against those files with warnings treated as errors.

```text
Source of the definitions, guarantee and algorithm
RationalSelection warnings 1
MetricInput warnings 3
RandomizedMetricKMeansTarget warnings 0
ClaudeTargetRestatement warnings 0
OpenAIGridStartRows warnings 0
OpenAIGridInitialState warnings 0
OpenAIGridCentersContext warnings 0
OpenAIGridAcceptance warnings 0
OpenAIGridTicketStep warnings 0
RandomizedMetricKMeansProof warnings 0
RandomizedMetricKMeansStatement warnings 0
KMeansHistory.randomized_metric_kmeans : KMeansHistory.RandomizedMetricKMeansTarget
'KMeansHistory.randomized_metric_kmeans' depends on axioms: [propext, Classical.choice, Quot.sound]
'KMeansHistory.randomized_metric_kmeans_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'KMeansHistory.randomized_metric_kmeans_legacy' depends on axioms: [propext, Classical.choice, Quot.sound]
'KMeansAudit.audit' depends on axioms: [propext, Classical.choice, Quot.sound]
'KMeansAudit.zero_opt' depends on axioms: [propext, Classical.choice, Quot.sound]
'KMeansAudit.joint_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
1 2 distinct instance encodings
2 48 distinct instance encodings
3 2304 distinct instance encodings
4 246784 distinct instance encodings
metrics 510 instances 249138 zero_opt 84525 empty_clients 15725 ties 53318 assignment comparisons 117062
```
