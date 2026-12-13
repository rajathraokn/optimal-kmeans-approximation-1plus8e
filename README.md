# A (1 + 8/e + ε)-approximation for metric k-means, formalized in Lean

The repository contains a Lean 4 proof that, for every fixed ε > 0, metric k-means with a finite set of candidate centers has a randomized polynomial-time (1 + 8/e + ε)-approximation algorithm. The algorithm never returns a wrong answer.

- Lean `v4.34.1` and Mathlib [`d13f23b`](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612).
- Main theorem: `KMeansHistory.randomized_metric_kmeans : KMeansHistory.RandomizedMetricKMeansTarget`. It is in [src/RandomizedMetricKMeansProof.lean](src/RandomizedMetricKMeansProof.lean); the same theorem with the definitions unfolded is in [src/RandomizedMetricKMeansStatement.lean](src/RandomizedMetricKMeansStatement.lean).
- Axioms: only `propext`, `Classical.choice` and `Quot.sound`. The proof contains no `sorry`, `native_decide` or other added axiom.

## Theorem

Fix ε > 0. There is a randomized algorithm with the following guarantee. Its input is a finite metric space (V, d) with rational distances, a set of clients C ⊆ V, a set of candidate centers F ⊆ V and an integer k with 1 ≤ k ≤ |F|.

- It runs in time polynomial in the length of the input encoding.
- With probability at least 2/3 it outputs a set S ⊆ F with |S| = k and

  Σ_{j∈C} d(j, S)² ≤ (1 + 8/e + ε) · min { Σ_{j∈C} d(j, O)² : O ⊆ F, |O| = k }.

- Otherwise it outputs nothing. It never outputs a set that violates this bound.

Here d(j, S) = min_{i∈S} d(j, i).

## Context

**Lower bound.** For general metrics, k-means with candidate centers cannot be approximated within 1 + 8/e − ε ≈ 3.94 in polynomial time unless NP ⊆ DTIME(n^{O(log log n)}). This follows from the max-coverage reduction of Guha and Khuller [GK99] and Jain, Mahdian and Saberi [JMS02], applied to squared distances. Ahmadian et al. [ANSW17] note that it applies to k-means. Cohen-Addad et al. [CGKLL19] show the same threshold is tight even for FPT-time algorithms, under Gap-ETH. The theorem above matches this threshold.

**Previous polynomial-time upper bounds** for metric k-means (sum of squared distances, centers from a candidate set):

| Ratio | Reference |
|---|---|
| 25 + ε | Local search, Gupta and Tangwongsan [GT08] |
| 9 + ε | Ahmadian, Norouzi-Fard, Svensson and Ward [ANSW17] |
| 3 + 2√2 + ε < 5.83 | Charikar, Cohen-Addad, Gao, Grandoni, Lee and van Wijland [CCGGLW25] |
| 5 + ε | Byrka, Guo, Hu, Li, Wan and Wang [BGHLWW26] |
| 4.9 + ε | Anand, Charikar, Cohen-Addad, Gao, Grandoni, Lee, Sharma and van Wijland [ACCGGLSW26] |
| 1 + 8/e + ε | This repository (randomized, formally verified) |

As far as we know, 4.9 + ε was the best previously claimed polynomial-time ratio for general metrics. A ratio of 1 + 8/e + ε was known only in FPT time [CGKLL19].

**Related results.**
- **Euclidean k-means** is easier: ratios below 1 + 8/e are known there, 3 + ln 2 + ε [ACCGGLSW26] and 11/3 + ε [BGHLSVWW26].
- **Metric k-median:** the analogous threshold 1 + 2/e was recently matched by a deterministic (1 + 2/e + ε)-approximation [OAI26]. This proof builds on that work and its Lean library.

**References**

- [GK99] S. Guha, S. Khuller. Greedy strikes back: improved facility location algorithms. *J. Algorithms* 31(1):228–248, 1999.
- [JMS02] K. Jain, M. Mahdian, A. Saberi. A new greedy approach for facility location problems. *STOC 2002*, 731–740.
- [ANSW17] S. Ahmadian, A. Norouzi-Fard, O. Svensson, J. Ward. Better guarantees for k-means and Euclidean k-median by primal-dual algorithms. *FOCS 2017*; *SIAM J. Comput.* 49(4), 2020. [arXiv:1612.07925](https://arxiv.org/abs/1612.07925)
- [GT08] A. Gupta, K. Tangwongsan. Simpler analyses of local search algorithms for facility location. 2008. [arXiv:0809.2554](https://arxiv.org/abs/0809.2554)
- [CGKLL19] V. Cohen-Addad, A. Gupta, A. Kumar, E. Lee, J. Li. Tight FPT approximations for k-median and k-means. *ICALP 2019*. [arXiv:1904.12334](https://arxiv.org/abs/1904.12334)
- [CCGGLW25] M. Charikar, V. Cohen-Addad, R. Gao, F. Grandoni, E. Lee, E. van Wijland. An improved greedy approximation for (metric) k-means. *FOCS 2025*. [arXiv:2605.29165](https://arxiv.org/abs/2605.29165)
- [BGHLWW26] J. Byrka, Y. Guo, Y. Hu, S. Li, C. Wan, Z. Wang. k-Clustering via iterative randomized rounding. *FOCS 2026*. [arXiv:2604.06046](https://arxiv.org/abs/2604.06046)
- [ACCGGLSW26] A. Anand, M. Charikar, V. Cohen-Addad, R. Gao, F. Grandoni, E. Lee, A. Sharma, E. van Wijland. Spectral dual fitting for k-means. 2026. [arXiv:2607.14654](https://arxiv.org/abs/2607.14654)
- [BGHLSVWW26] J. Byrka, Y. Guo, Y. S. Hu, S. Li, Y. Shin, P. Vajanopath, C. Wan, Z. Wang. Iterative randomized rounding for k-median in general and Euclidean metrics. 2026. [arXiv:2610.31229](https://arxiv.org/abs/2610.31229)
- [OAI26] OpenAI. The approximation threshold for metric k-median. Preprint, 24 September 2026. [github.com/openai/math](https://github.com/openai/math)

## The formal statement

The statement is [src/RandomizedMetricKMeansTarget.lean](src/RandomizedMetricKMeansTarget.lean). Its input type, encoding and cost are defined in [src/MetricInput.lean](src/MetricInput.lean) and [src/RationalSelection.lean](src/RationalSelection.lean).

```lean
def MetricInput.goodKMeansMask (I : MetricInput) (ε : ℝ) (out : List Bool) : Prop :=
  let S := readMask I.n out
  out.length = I.n ∧ S ⊆ I.facilities ∧ S.card = I.k ∧
    ∀ O ⊆ I.facilities, O.card = I.k →
      (rationalCost I.d I.clients S : ℝ) ≤
        (1 + 8 / Real.exp 1 + ε) * (rationalCost I.d I.clients O : ℝ)

def RandomizedMetricKMeansTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (coins : Polynomial ℕ) (run : List Bool → List Bool),
    ∃ B : Turing.TM2ComputableInPolyTime bitEncoding bitEncoding run,
      (∀ a, Finite (B.tm.Γ a)) ∧ ∀ I : MetricInput,
        let Seed := Fin (coins.eval I.encode.length) → Bool
        let out := fun s : Seed => run (frame I.encode ++ List.ofFn s)
        (∀ s, out s = [] ∨ I.goodKMeansMask ε (out s)) ∧
        2 * Fintype.card Seed ≤ 3 * (Finset.univ.filter (fun s : Seed => out s ≠ [])).card
```

In words:

- **Input.** A `MetricInput` is a finite metric on n points with rational distances, a set of clients, a set of eligible facilities and a number k with 1 ≤ k ≤ |facilities|.
- **Cost.** `rationalCost d clients S` is the sum, over the clients, of the squared distance to the nearest point of S.
- **Machine.** For each ε there is one Turing machine (Mathlib's multi-stack `TM2` model, with finite alphabets on every stack) and one polynomial `coins`. Its input is the self-delimiting binary encoding of the instance followed by `coins(n)` uniformly random bits, where n is the length of the instance encoding `I.encode` before framing.
- **Running time.** The machine halts within a polynomial number of steps in the input length, on every input word.
- **Output.** Every output is either empty (timeout) or a mask of exactly k eligible facilities whose cost is at most (1 + 8/e + ε) times the cost of **every** eligible k-set. At least two thirds of the random seeds give a non-empty output.

### Scope

- **Randomized.** Lean proves the randomized form above. A deterministic version is not formalized.
- **ε is fixed.** The machine and both polynomials may depend on ε. The theorem asserts that they exist; the proof is classical.
- **Time is counted in TM2 steps.** Relating this to single-tape Turing machine time is the standard simulation, which is not proved here.
- **Inputs must be a genuine metric** (`d i j = 0 → i = j`), and the clients form a set. Repeated or weighted clients cannot be encoded as co-located copies.

## Building

Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get        # downloads Mathlib's prebuilt objects
LEAN_NUM_THREADS=3 lake build
```

`LEAN_NUM_THREADS` limits the number of parallel compiles. Some kernel modules use up to 4 GB of memory each, so set it to fit your machine. A full build is about 15 CPU-hours, most of it in [kernel/generated](kernel/generated).

Then check the result:

```sh
lake env lean scripts/CheckAxioms.lean          # prints the type and the axioms of the final theorems
lake env lean --run scripts/Replay.lean         # re-checks everything from an empty kernel environment (hours)
python3 scripts/check_vendor.py                 # vendored OpenAI files match upstream
```

[scripts/parallel-check/](scripts/parallel-check/) is a faster alternative to `Replay.lean` that checks modules in parallel. It passed on 12 December 2026 for all 210,773 constants.

## Layout

| Path | Contents |
|---|---|
| `src/` | The proof: 513 modules, including the soundness proof of the numerical kernel |
| `kernel/generated/` | 4,897 generated certificate modules for one numerical inequality (see [kernel/README.md](kernel/README.md)) |
| `kernel/generator/`, `kernel/trees/` | The untrusted generator and its input trees |
| `vendor/OAI/` | OpenAI's k-median library, unmodified (Apache-2.0, see [vendor/README.md](vendor/README.md)) |
| `scripts/` | Axiom check, kernel replay (sequential and parallel), vendor check, independent audit (`Independent.lean`, `stress.py`, report in `IndependentReview.md`) |

## Encoding note

Mathlib `d13f23b` takes encoding *functions* in `TM2ComputableInPolyTime`. Earlier Mathlib versions took `FinEncoding` structures. The target therefore uses `bitEncoding := id` on `List Bool`. [src/ClaudeTargetRestatement.lean](src/ClaudeTargetRestatement.lean) proves `RandomizedMetricKMeansTarget ↔ Legacy420.RandomizedMetricKMeansTarget`, where the legacy target is the earlier `FinEncoding` formulation. `randomized_metric_kmeans_legacy` gives the legacy form as a corollary.

The proof was first developed on Lean 4.20.1 with Mathlib `5c0c94b` and then ported. Some module comments still refer to that earlier toolchain; this repository builds only with the pinned Lean 4.34.1.

## Credits

The proof was developed with AI systems:

- **Codex Astra** (OpenAI): coordination and large parts of the proof.
- **Claude Opus** (Anthropic): the port to Lean 4.34.1, the LP query input and field machines, the bridges for the restated target, and the kernel checks.
- **Open-weight models**, run locally through Ollama: they proved individual lemmas sent to a local proof queue.
  - gpt-oss 20B
  - Qwen3.5 9B
  - Qwen3 14B
  - Qwen2.5-Coder 7B
  - BFS-Prover-V1 7B
  - Kimina-Prover-Preview-Distill 1.5B
  - DeepSeek-Prover-V2 7B
  - Goedel-Prover-V2 8B

Every contribution, whatever its source, is checked by the Lean kernel. Trust in the result does not depend on who or what wrote a proof.

The proof builds on [Mathlib](https://github.com/leanprover-community/mathlib4) and on OpenAI's [k-median library](https://github.com/openai/math). OpenAI's polynomial-time machine constructions and LP solver are used directly.

## Licence

No licence has been chosen yet for the code in this repository. The vendored OpenAI library in `vendor/OAI/` is under Apache-2.0 (`vendor/LICENSE-OpenAI-Math`).
