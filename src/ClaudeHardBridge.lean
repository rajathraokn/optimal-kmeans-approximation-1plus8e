import ClaudeHardSource
import PreparedExact
import ClaudeQueryBridge

/-!
# The hard-restriction test on masks is the project's test

Lean 4.20.1. The same-source mask functions of `ClaudeHardSource` agree with the project's
`HardRestriction` and with its empty answer, on the masks `KMeansHistory.mask`.

* `subsetMask_ofFn`, `countMask_ofFn`: inclusion and counting on masks written with `List.ofFn`.
* `subsetMask_mask`, `countMask_mask`: on the masks of sets of points, inclusion of the sets and
  their cardinality.
* `hardMask_iff`, `hardMask_mask`: `hardMask k (mask C) (mask F) (mask G)` decides
  `HardRestriction C F k G`.
* `emptyMask_eq`: `emptyMask n` is the mask of the empty set.
* `hardMask_tableOf`, `emptyMask_tableOf`: the same on the table `tableOf I` of an instance, with
  the masks `QueryInput.mask` of the restricted input `restrictedInput (tableOf I) G` read by the
  Lean 4.34.1 machines.
-/

namespace KMeansRuntime.Hard
open KMeansHistory KMeansPhysicalCopies

theorem subsetMask_ofFn {n : ℕ} (p q : Fin n → Bool) :
    subsetMask (List.ofFn p) (List.ofFn q) = true ↔ ∀ i, p i = true → q i = true := by
  induction n with
  | zero => simp [subsetMask]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, subsetMask, Bool.and_eq_true,
      ih (fun i => p i.succ) (fun i => q i.succ), Fin.forall_fin_succ]
    cases p 0 <;> cases q 0 <;> simp

theorem countMask_ofFn {n : ℕ} (p : Fin n → Bool) :
    countMask (List.ofFn p) = ∑ i, if p i = true then 1 else 0 := by
  induction n with
  | zero => simp [countMask]
  | succ n ih =>
    have h := ih (fun i => p i.succ)
    simp only [countMask] at h ⊢
    rw [List.ofFn_succ, List.count_cons, h, Fin.sum_univ_succ]
    cases p 0 <;> simp [Nat.add_comm]

theorem subsetMask_mask {n : ℕ} (S T : Finset (Fin n)) :
    subsetMask (mask S) (mask T) = decide (S ⊆ T) := by
  rw [Bool.eq_iff_iff, mask, mask, subsetMask_ofFn, decide_eq_true_iff]
  simp only [decide_eq_true_eq]
  rfl

theorem countMask_mask {n : ℕ} (S : Finset (Fin n)) : countMask (mask S) = S.card := by
  rw [mask, countMask_ofFn]
  simp only [decide_eq_true_eq]
  rw [Finset.sum_boole]
  simp

/-- The mask test holds exactly for hard restrictions. -/
theorem hardMask_iff {n : ℕ} (k : ℕ) (C F G : Finset (Fin n)) :
    hardMask k (mask C) (mask F) (mask G) = true ↔ HardRestriction C F k G := by
  simp only [hardMask, subsetMask_mask, countMask_mask, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, HardRestriction]
  constructor
  · rintro ⟨⟨hGF, hk⟩, hC⟩
    refine ⟨hGF, hk, fun h => ?_⟩
    simp [h.1, h.2] at hC
  · rintro ⟨hGF, hk, hC⟩
    refine ⟨⟨hGF, hk⟩, ?_⟩
    by_cases h1 : C ⊆ G
    · have h2 : ¬ C.card ≤ k := fun h2 => hC ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- **The hard test on masks.** For any decision procedure of `HardRestriction`. -/
theorem hardMask_mask {n : ℕ} (k : ℕ) (C F G : Finset (Fin n))
    [Decidable (HardRestriction C F k G)] :
    hardMask k (mask C) (mask F) (mask G) = decide (HardRestriction C F k G) := by
  rw [Bool.eq_iff_iff, hardMask_iff, decide_eq_true_iff]

/-- The empty answer. -/
theorem emptyMask_eq (n : ℕ) : emptyMask n = mask (∅ : Finset (Fin n)) := by
  simp [emptyMask, mask, List.ofFn_const]

/-- **The hard test on the table of an instance.** The test on the fields of `tableOf I` and the
restriction mask decides `HardRestriction`. -/
theorem hardMask_tableOf (I : MetricInput) (G : Finset (Fin I.n))
    [Decidable (HardRestriction I.clients I.facilities I.k G)] :
    hardMask (KMeansLP.QueryBridge.tableOf I).k
        (KMeansLP.QueryInput.mask (KMeansLP.QueryBridge.tableOf I).clients)
        (KMeansLP.QueryInput.mask (KMeansLP.QueryBridge.tableOf I).facilities)
        (KMeansLP.QueryInput.mask G) =
      decide (HardRestriction I.clients I.facilities I.k G) :=
  hardMask_mask I.k I.clients I.facilities G

/-- The empty answer on the table of an instance. -/
theorem emptyMask_tableOf (I : MetricInput) :
    emptyMask (KMeansLP.QueryBridge.tableOf I).n = mask (∅ : Finset (Fin I.n)) :=
  emptyMask_eq I.n

#print axioms subsetMask_ofFn
#print axioms countMask_ofFn
#print axioms subsetMask_mask
#print axioms countMask_mask
#print axioms hardMask_iff
#print axioms hardMask_mask
#print axioms emptyMask_eq
#print axioms hardMask_tableOf
#print axioms emptyMask_tableOf

end KMeansRuntime.Hard
