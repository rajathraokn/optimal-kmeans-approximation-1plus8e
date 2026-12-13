import ClaudeCentersBridge
import ClaudeCentersPassSource
import RandomizedRestriction
import LPRestricted

/-!
# The pass test of the program's plan, read from state words

Project Lean 4.20.1. `ClaudeCentersPassSource` is compiled from the same source on this toolchain
and on OpenAI's pinned Lean 4.34.1. This file proves that its word function `passWord` is the
project's `trialPass` on the masks of the centers, and states the pass and centers clauses of
`SamplerRun` for one word function of `G` each.

* `eligibleWord_iff`: on masks, `eligibleWord (mask G) b (mask S)` is
  `S.Nonempty ∧ S ⊆ G ∧ S.card ≤ b` (`someBit_iff`, `insideBits_iff`, `fewBits_iff`).
* `leastOf_eq`: `leastOf` is `Finset.min'` of the values of the list.
* `distRows d`: the rows of the distances; `costOf_mask`: `costOf (distRows d) (mask C) (mask S)` is
  `rationalCost d C S` (`clientCostOf_mask`: the summands are `clientCost d j S`).
* `passCtxOf G C d b bound` and `passWord_eq`, `passWord_plan`: **`passWord (passCtxOf G C d (k + c)
  (β * L)) (mask (P.centers u))` is `trialPass P d C G k c β L u`**, for every decidable equality on
  the points.
* `programPass`, `samplerRun_pass_clause`: the pass clause
  `∀ x, passW G (code G x) = trialPass P I.d U.clients G I.k (allowance) A.threshold Ld x` of
  `SamplerRun`, in its context (the decidable equality of `LinearOrder`, `open scoped Classical`),
  with `passW = programPass I A grids` and `code G = stateWord`.
* `samplerRun_centers_clause`: the centers clause `∀ x, centersOf G (code G x) = codeF (P.centers x)`
  of `SamplerRun` in its context, with `centersOf = programCenters I A grids` and `codeF = mask`.

The Lean 4.34.1 machine for `passWord` on `pairBits (passCtxWord p, cm)` and for
`passWord p (centersWord c w)` on `pairBits (passCtxWord p, pairBits (ctxWord c, w))` is
`ClaudeCentersPassMachine`.
-/

namespace KMeansRuntime.Centers
open KMeansPhysicalCopies KMeansRuntime.StateWord

/-! ## Eligibility on masks -/

theorem someBit_iff {k : ℕ} (S : Finset (Fin k)) :
    someBit (KMeansHistory.mask S) = true ↔ S.Nonempty := by
  unfold someBit KMeansHistory.mask
  rw [any_ofFn]
  simp only [id, decide_eq_true_eq]
  exact Iff.rfl

theorem insideBits_iff {k : ℕ} (S G : Finset (Fin k)) :
    insideBits (KMeansHistory.mask S) (KMeansHistory.mask G) = true ↔ S ⊆ G := by
  have hm : (KMeansHistory.mask G).map not = List.ofFn (fun i => !decide (i ∈ G)) := by
    rw [KMeansHistory.mask, List.map_ofFn]
    rfl
  have key : meets (KMeansHistory.mask S) ((KMeansHistory.mask G).map not) = true ↔
      ∃ i, i ∈ S ∧ i ∉ G := by
    rw [hm, KMeansHistory.mask, meets_ofFn]
    simp
  unfold insideBits
  constructor
  · intro h i hi
    by_contra hG
    rw [key.mpr ⟨i, hi, hG⟩] at h
    exact absurd h (by decide)
  · intro h
    cases hb : meets (KMeansHistory.mask S) ((KMeansHistory.mask G).map not) with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hG⟩ := key.mp hb
      exact absurd (h hi) hG

theorem fewBits_iff {k : ℕ} (S : Finset (Fin k)) (b : ℕ) :
    fewBits b (KMeansHistory.mask S) = true ↔ S.card ≤ b := by
  unfold fewBits
  rw [members_mask, List.length_map, Finset.length_sort, decide_eq_true_iff]

/-- **Eligibility on masks.** -/
theorem eligibleWord_iff {k : ℕ} (G S : Finset (Fin k)) (b : ℕ) :
    eligibleWord (KMeansHistory.mask G) b (KMeansHistory.mask S) = true ↔
      S.Nonempty ∧ S ⊆ G ∧ S.card ≤ b := by
  unfold eligibleWord
  rw [Bool.and_eq_true, Bool.and_eq_true, someBit_iff, insideBits_iff, fewBits_iff]
  exact and_assoc

/-! ## The least value -/

theorem leastStep_ne_none (acc : Option ℚ) (q : ℚ) : leastStep acc q ≠ none := by
  cases acc with
  | none => exact Option.some_ne_none q
  | some a => by_cases h : a ≤ q <;> simp [leastStep, h]

theorem foldl_leastStep_ne_none : ∀ (qs : List ℚ) (acc : Option ℚ), acc ≠ none →
    qs.foldl leastStep acc ≠ none
  | [], _, h => h
  | q :: qs, acc, _ => foldl_leastStep_ne_none qs (leastStep acc q) (leastStep_ne_none acc q)

/-- The value of the fold is the first value or a later one, and at most every value. -/
theorem leastStep_fold_spec : ∀ (qs : List ℚ) (acc : Option ℚ) (a : ℚ),
    qs.foldl leastStep acc = some a →
      (acc = some a ∨ a ∈ qs) ∧ (∀ b, acc = some b → a ≤ b) ∧ ∀ q ∈ qs, a ≤ q
  | [], acc, a, h => by
    have h' : acc = some a := h
    refine ⟨Or.inl h', fun b hb => ?_, fun q hq => absurd hq (by simp)⟩
    rw [h'] at hb
    exact le_of_eq (Option.some.inj hb)
  | q :: qs, acc, a, h => by
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2, h3⟩ := leastStep_fold_spec qs (leastStep acc q) a h
    cases acc with
    | none =>
      have e : leastStep none q = some q := rfl
      rw [e] at h1 h2
      have haq : a ≤ q := h2 q rfl
      refine ⟨Or.inr ?_, fun b hb => absurd hb (by simp), ?_⟩
      · rcases h1 with h1 | h1
        · rw [Option.some.inj h1]
          exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons_of_mem q h1
      · intro q' hq'
        rcases List.mem_cons.mp hq' with h' | h'
        · rw [h']
          exact haq
        · exact h3 q' h'
    | some b =>
      by_cases hbq : b ≤ q
      · have e : leastStep (some b) q = some b := by simp [leastStep, hbq]
        rw [e] at h1 h2
        have hab : a ≤ b := h2 b rfl
        refine ⟨?_, fun b' hb' => ?_, ?_⟩
        · rcases h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem q h1)
        · rw [← Option.some.inj hb']
          exact hab
        · intro q' hq'
          rcases List.mem_cons.mp hq' with h' | h'
          · rw [h']
            exact hab.trans hbq
          · exact h3 q' h'
      · have e : leastStep (some b) q = some q := by simp [leastStep, hbq]
        rw [e] at h1 h2
        have haq : a ≤ q := h2 q rfl
        have hqb : q ≤ b := (le_total b q).resolve_left hbq
        refine ⟨?_, fun b' hb' => ?_, ?_⟩
        · rcases h1 with h1 | h1
          · rw [Option.some.inj h1]
            exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
          · exact Or.inr (List.mem_cons_of_mem q h1)
        · rw [← Option.some.inj hb']
          exact haq.trans hqb
        · intro q' hq'
          rcases List.mem_cons.mp hq' with h' | h'
          · rw [h']
            exact haq
          · exact h3 q' h'

/-- **`leastOf` is the least value.** -/
theorem leastOf_eq {T : Finset ℚ} (hT : T.Nonempty) (qs : List ℚ) (hq : ∀ q, q ∈ qs ↔ q ∈ T) :
    leastOf qs = some (T.min' hT) := by
  cases qs with
  | nil =>
    obtain ⟨t, ht⟩ := hT
    exact absurd ((hq t).mpr ht) (by simp)
  | cons q0 rest =>
    have hne : leastOf (q0 :: rest) ≠ none := by
      unfold leastOf
      rw [List.foldl_cons]
      exact foldl_leastStep_ne_none rest _ (leastStep_ne_none none q0)
    cases ha : leastOf (q0 :: rest) with
    | none => exact absurd ha hne
    | some a =>
      obtain ⟨h1, -, h3⟩ := leastStep_fold_spec (q0 :: rest) none a ha
      have hmem : a ∈ q0 :: rest := h1.resolve_left (by simp)
      congr 1
      apply le_antisymm
      · exact Finset.le_min' T hT a (fun y hy => h3 y ((hq y).mpr hy))
      · exact Finset.min'_le T a ((hq a).mp hmem)

/-! ## The cost -/

/-- The rows of the distances. -/
def distRows {k : ℕ} (d : Fin k → Fin k → ℚ) : List (List ℚ) :=
  List.ofFn (fun j => List.ofFn (fun i => d j i))

theorem distRows_getD {k : ℕ} (d : Fin k → Fin k → ℚ) (j i : Fin k) :
    ((distRows d).getD j.val []).getD i.val 0 = d j i := by
  simp [distRows]

theorem items_mask {k : ℕ} (d : Fin k → Fin k → ℚ) (S : Finset (Fin k)) (j : Fin k) :
    (members (KMeansHistory.mask S)).map (fun i => ((distRows d).getD j.val []).getD i 0) =
      (S.sort (· ≤ ·)).map (d j) := by
  rw [members_mask, List.map_map]
  apply List.map_congr_left
  intro i _
  exact distRows_getD d j i

theorem clientCostOf_mask {k : ℕ} [DecidableEq (Fin k)] (d : Fin k → Fin k → ℚ)
    (S : Finset (Fin k)) (j : Fin k) :
    clientCostOf (distRows d) (KMeansHistory.mask S) j.val = KMeansHistory.clientCost d j S := by
  unfold clientCostOf KMeansHistory.clientCost
  rw [items_mask]
  by_cases h : S.Nonempty
  · rw [dif_pos h, leastOf_eq (h.image (d j)) _ (fun q => by simp)]
    rfl
  · rw [dif_neg h, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sort_empty]
    simp [leastOf]

theorem rationalCost_eq_sum {k : ℕ} [DecidableEq (Fin k)] (d : Fin k → Fin k → ℚ)
    (C S : Finset (Fin k)) :
    KMeansHistory.rationalCost d C S = ∑ j ∈ C, KMeansHistory.clientCost d j S := by
  unfold KMeansHistory.rationalCost KMeansHistory.clientCost
  by_cases h : S.Nonempty
  · simp only [dif_pos h]
  · simp only [dif_neg h, Finset.sum_const_zero]

/-- **The cost on masks.** -/
theorem costOf_mask {k : ℕ} [DecidableEq (Fin k)] (d : Fin k → Fin k → ℚ) (C S : Finset (Fin k)) :
    costOf (distRows d) (KMeansHistory.mask C) (KMeansHistory.mask S) =
      KMeansHistory.rationalCost d C S := by
  have h2 := List.sum_toFinset (fun j : Fin k => KMeansHistory.clientCost d j S)
    (Finset.sort_nodup C (· ≤ ·))
  rw [Finset.sort_toFinset] at h2
  rw [rationalCost_eq_sum, costOf, members_mask, List.map_map, h2]
  congr 1
  apply List.map_congr_left
  intro j _
  exact clientCostOf_mask d S j

/-! ## The pass test -/

/-- The pass context of a restriction `G`, clients `C`, distances `d`, `b` slots and a bound. -/
def passCtxOf {k : ℕ} (G C : Finset (Fin k)) (d : Fin k → Fin k → ℚ) (b : ℕ) (bound : ℚ) :
    PassCtx where
  restr := KMeansHistory.mask G
  slots := b
  clients := KMeansHistory.mask C
  dist := distRows d
  bound := bound

/-- **The pass test on masks**, for every decidable equality on the points. -/
theorem passWord_eq {k : ℕ} [iF : DecidableEq (Fin k)] (G C S : Finset (Fin k))
    (d : Fin k → Fin k → ℚ) (b : ℕ) (bound : ℚ) :
    passWord (passCtxOf G C d b bound) (KMeansHistory.mask S) =
      (decide (S.Nonempty ∧ S ⊆ G ∧ S.card ≤ b) &&
        decide (KMeansHistory.rationalCost d C S ≤ bound)) := by
  apply Bool.eq_iff_iff.mpr
  show (eligibleWord (KMeansHistory.mask G) b (KMeansHistory.mask S) &&
    decide (costOf (distRows d) (KMeansHistory.mask C) (KMeansHistory.mask S) ≤ bound)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, eligibleWord_iff, costOf_mask, decide_eq_true_iff,
    decide_eq_true_iff]

/-- **`passWord` is `trialPass`** on the mask of the centers of a plan. -/
theorem passWord_plan {k : ℕ} [iF : DecidableEq (Fin k)] {σ : Type*}
    (P : KMeansHistory.Plan (Fin k) σ) (d : Fin k → Fin k → ℚ) (C G : Finset (Fin k))
    (kk c : ℕ) (β L : ℚ) (u : σ) :
    passWord (passCtxOf G C d (kk + c) (β * L)) (KMeansHistory.mask (P.centers u)) =
      KMeansHistory.trialPass P d C G kk c β L u :=
  passWord_eq G C (P.centers u) d (kk + c) (β * L)

/-! ## The clauses of `SamplerRun` -/

/-- The pass word function of the program on a grid family: `passWord` of the pass context of the
restriction (bound `A.threshold * Ld`, `Ld` the dual value of its LP) on `centersWord` of the
context of the prepared run, on hard restrictions, and `false` elsewhere. It does not depend on
the proof of `HardRestriction`. -/
noncomputable def programPass {ε : ℝ} (I : KMeansHistory.MetricInput) (A : RandomAccuracy ε)
    (grids : I.BudgetedGrids A.plan) (G : Finset (Fin I.n)) (w : List Bool) : Bool := by
  classical
  letI : MetricSpace (Fin I.n) := I.space
  letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
  exact if hg : HardRestriction I.clients I.facilities I.k G then
    passWord (passCtxOf G (grids.build G hg).run.clients I.d
        (I.k + A.plan.schedule.allowance A.plan.error)
        (A.threshold * KMeansHistory.dualValue (grids.build G hg).run.clients G I.k
          (KMeansLP.extendZero (grids.build G hg).run.clients (grids.build G hg).lp.α)
          (KMeansLP.extendZero G (grids.build G hg).lp.μ) (grids.build G hg).lp.rent))
      (centersWord (ctxOf (grids.build G hg).run I.d) w)
  else false

section SamplerClauses
open KMeansLP
open scoped Classical

/-- **The pass clause of `SamplerRun`.** In the context of `SamplerRun`, for every grid family and
hard restriction `G`, `programPass I A grids G` maps the state word of every state to the project's
`trialPass` of the plan with the dual value `Ld` of the restricted LP. -/
theorem samplerRun_pass_clause {ε : ℝ} (I : KMeansHistory.MetricInput) (A : RandomAccuracy ε)
    (grids : I.BudgetedGrids A.plan) (G : Finset (Fin I.n))
    (hg : HardRestriction I.clients I.facilities I.k G) :
    letI : MetricSpace (Fin I.n) := I.space
    letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
    let D := grids.build G hg
    let U := D.run
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) A.plan.schedule
      (A.plan.schedule.threshold A.plan.error)
    let Ld := KMeansHistory.dualValue U.clients G I.k (extendZero U.clients D.lp.α)
      (extendZero G D.lp.μ) D.lp.rent
    ∀ x : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent),
      programPass I A grids G (stateWord x) =
        KMeansHistory.trialPass P I.d U.clients G I.k (A.plan.schedule.allowance A.plan.error)
          A.threshold Ld x := by
  intro D U P Ld x
  unfold programPass
  rw [dif_pos hg]
  exact (congrArg (passWord _) (centersWord_stateWord
      (iN := fun a b => LinearOrder.toDecidableEq a b) U I.d x)).trans
    (passWord_plan (iF := fun a b => LinearOrder.toDecidableEq a b) P I.d U.clients G I.k
      (A.plan.schedule.allowance A.plan.error) A.threshold Ld x)

/-- **The centers clause of `SamplerRun`**, in its context: `programCenters I A grids G` maps the
state word of every state to the mask of its centers. -/
theorem samplerRun_centers_clause {ε : ℝ} (I : KMeansHistory.MetricInput)
    (A : RandomAccuracy ε) (grids : I.BudgetedGrids A.plan) (G : Finset (Fin I.n))
    (hg : HardRestriction I.clients I.facilities I.k G) :
    letI : MetricSpace (Fin I.n) := I.space
    letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
    let D := grids.build G hg
    let U := D.run
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) A.plan.schedule
      (A.plan.schedule.threshold A.plan.error)
    ∀ x : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent),
      programCenters I A grids G (stateWord x) = KMeansHistory.mask (P.centers x) := by
  intro D U P x
  unfold programCenters
  rw [dif_pos hg]
  exact centersWord_stateWord (iN := fun a b => LinearOrder.toDecidableEq a b) U I.d x

end SamplerClauses

#print axioms someBit_iff
#print axioms insideBits_iff
#print axioms fewBits_iff
#print axioms eligibleWord_iff
#print axioms leastStep_ne_none
#print axioms foldl_leastStep_ne_none
#print axioms leastStep_fold_spec
#print axioms leastOf_eq
#print axioms distRows
#print axioms distRows_getD
#print axioms items_mask
#print axioms clientCostOf_mask
#print axioms rationalCost_eq_sum
#print axioms costOf_mask
#print axioms passCtxOf
#print axioms passWord_eq
#print axioms passWord_plan
#print axioms programPass
#print axioms samplerRun_pass_clause
#print axioms samplerRun_centers_clause

end KMeansRuntime.Centers
