import ClaudeStateWord
import ClaudeSamplerAnswer

/-!
# From the sampler machine's output formula to `SamplerRun`

Lean 4.20.1. On Lean 4.34.1, `samplerRun_frame_ticket` (`ClaudeRuntimeCompose`) gives the output
of the composed sampler machine on `frameWord e ++ bits`:
`((collectWith (segmentAnswer hard easy (fun g t v => ticketTableOf (atomsOf g t v)) a pass
centersOf R W fuel) gs (chunkRows M gs.length bits)).map finishOf).getD []`.
`samplerRun_frame_segment` (`ClaudeAnswerCompose`) states it with the same-source `segmentAnswer`
(`ClaudeSamplerAnswer`), and `collectWith` and `chunkRows` are same-source too
(`ClaudeSamplerSource`). This file proves that the formula gives `SamplerRun`, and hence
`RandomizedMetricKMeansTarget`, once the word functions agree with the project's objects on the
coded queries and states.

* `queryList_ne_nil`: the query list is never empty; it contains the restriction of the empty
  guess.
* `FrameRun A K run`: on every instance, the output of `run` on the framed instance and a seed of
  `seedLength A K N` bits has the formula above for word functions `hard`, `easy`, `rowsW`, `a`,
  `passW`, `centersW` and `finishOf` that agree with the project's objects. The finishing word is
  required only on nonempty answer lists, because a collection over the nonempty query list is
  nonempty (`collectWith_ne_nil`). A machine that never reads the instance at its finishing step
  can therefore meet it.
* `samplerRun_of_frame`: `FrameRun A K run` for a polynomial-time `run` with finite tape alphabets
  gives `SamplerRun A K`.
* `StateFrameRun A K run`: the same with the fixed state encoding `stateWord` and rows
  `ticketTableOf (atomsW g t v)`. The atoms must agree with `wordAtoms` only on the executed rounds
  `t < rounds`. At later rounds they are arbitrary, because the clocks of those rounds are classical
  choices without a size bound. This is the shape of the conclusion of `samplerRun_frame_ticket`.
  `samplerRun_of_stateFrame`: it gives `SamplerRun A K`.
* `target_of_stateFrame`: `RandomizedMetricKMeansTarget` from such a machine for each accuracy.
-/

namespace KMeansRuntime.Sampler
open KMeansHistory KMeansPhysicalCopies KMeansLP KMeansRuntime
open scoped Classical

/-- The query list contains the restriction of the empty guess, so it is never empty. -/
theorem queryList_ne_nil {X : Type*} [LinearOrder X] (d : X → X → ℚ) (F : Finset X) (t : ℕ) :
    queryList d F t ≠ [] := by
  have h : ([] : List (X × X)) ∈ KMeansBudget.guesses (F.sort (· ≤ ·) ×ˢ F.sort (· ≤ ·)) t :=
    (KMeansBudget.mem_guesses _ t []).2 ⟨Nat.zero_le t, fun _ h => by simp at h⟩
  exact List.ne_nil_of_mem (List.mem_map.2 ⟨[], h, rfl⟩)

/-- Two finishing maps that agree on every collected list give the same output word. -/
theorem getD_map_congr {α : Type*} (o : Option (List α)) (f g : List α → List Bool)
    (h : ∀ xs, o = some xs → f xs = g xs) : (o.map f).getD [] = (o.map g).getD [] := by
  cases o with
  | none => rfl
  | some xs => exact h xs rfl

open RoundingTable in
/-- **The output formula of the sampler machine, with word functions that agree with the
project's objects.** On every instance, `run` on the framed instance and a seed of
`seedLength A K N` bits returns the finishing word `finishOf` of the answers `segmentAnswer` to the
coded queries on consecutive segments of `segLength A K N` bits, and the empty word on a timeout.
The word functions agree with the project's objects on the coded queries and states. -/
def FrameRun {ε : ℝ} (A : RandomAccuracy ε) (K : ℕ) (run : List Bool → List Bool) : Prop :=
  ∀ I : MetricInput,
    letI : MetricSpace (Fin I.n) := I.space
    letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
    let Q := queryList I.d I.facilities A.depth
    let R := A.plan.schedule.rounds
    let W := programBlockBits (2^A.plan.exponent) (scheduleWidth A.plan.schedule)
      I.encode.length
    let M := segLength A K I.encode.length
    ∃ (grids : I.BudgetedGrids A.plan) (codeG codeF : Finset (Fin I.n) → List Bool)
      (code : ∀ G : Finset (Fin I.n),
        State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent) → List Bool)
      (hard : List Bool → Bool) (easy : List Bool → List Bool)
      (rowsW : List Bool → ℕ → List Bool → List (ℕ × List Bool)) (a : List Bool → List Bool)
      (passW : List Bool → List Bool → Bool) (centersW : List Bool → List Bool → List Bool)
      (finishOf : List (List Bool × List Bool) → List Bool),
      (∀ G ∈ Q, hard (codeG G) = decide (HardRestriction I.clients I.facilities I.k G)) ∧
      (∀ G ∈ Q, ¬ HardRestriction I.clients I.facilities I.k G → easy (codeG G) = codeF ∅) ∧
      (∀ G ∈ Q, ∀ hg : HardRestriction I.clients I.facilities I.k G,
        let D := grids.build G hg
        let U := D.run
        let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) A.plan.schedule
          (A.plan.schedule.threshold A.plan.error)
        let Ld := dualValue U.clients G I.k (extendZero U.clients D.lp.α)
          (extendZero G D.lp.μ) D.lp.rent
        a (codeG G) = code G U.initial ∧
        (∀ t < R, ∀ x, rowsW (codeG G) t (code G x) = codedTable (code G) (P.step t x)) ∧
        (∀ x, passW (codeG G) (code G x) =
          trialPass P I.d U.clients G I.k (A.plan.schedule.allowance A.plan.error)
            A.threshold Ld x) ∧
        (∀ x, centersW (codeG G) (code G x) = codeF (P.centers x))) ∧
      (∀ answers : List (Finset (Fin I.n) × Finset (Fin I.n)), answers ≠ [] →
        finishOf (answers.map (fun p => (codeG p.1, codeF p.2))) =
          mask (finishTable I.d I.clients I.facilities I.k A.depth
            (A.plan.schedule.allowance A.plan.error) answers)) ∧
      ∀ bits : List Bool, bits.length = seedLength A K I.encode.length →
        run (frameWord I.encode ++ bits) =
          ((collectWith (segmentAnswer hard easy rowsW a passW centersW
              (fun _ => R) (fun _ => W) (fun _ => K * Q.length))
            (Q.map codeG) (chunkRows M (Q.map codeG).length bits)).map finishOf).getD []

open RoundingTable in
/-- **`SamplerRun` from the output formula of the sampler machine.** A polynomial-time `run` with
finite tape alphabets and the output formula `FrameRun` satisfies `SamplerRun`. On the empty
answer list, which never occurs in a collection over the nonempty query list, the finishing map
is the finishing table of no answers. -/
theorem samplerRun_of_frame {ε : ℝ} (A : RandomAccuracy ε) (K : ℕ)
    (run : List Bool → List Bool)
    (B : Turing.TM2ComputableInPolyTime bitEncoding bitEncoding run)
    (hfin : ∀ a, Finite (B.tm.Γ a)) (h : FrameRun A K run) :
    SamplerRun A K := by
  refine ⟨run, B, hfin, fun I => ?_⟩
  letI : MetricSpace (Fin I.n) := I.space
  letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
  obtain ⟨grids, codeG, codeF, code, hard, easy, rowsW, a, passW, centersW, finishOf,
    hhard, heasy, hplan, hfinish, hout⟩ := h I
  let finishW : List (List Bool × List Bool) → List Bool := fun xs =>
    if xs = [] then mask (finishTable I.d I.clients I.facilities I.k A.depth
      (A.plan.schedule.allowance A.plan.error) []) else finishOf xs
  refine ⟨grids, codeG, codeF, code, fun G => rowsW (codeG G), fun G => passW (codeG G),
    fun G => centersW (codeG G),
    segmentAnswer hard easy rowsW a passW centersW (fun _ => A.plan.schedule.rounds)
      (fun _ => programBlockBits (2^A.plan.exponent) (scheduleWidth A.plan.schedule)
        I.encode.length)
      (fun _ => K * (queryList I.d I.facilities A.depth).length),
    finishW, ?_, ?_, ?_, ?_⟩
  · intro G hG hg
    obtain ⟨ha, hrows, hpass, hcent⟩ := hplan G hG hg
    refine ⟨hrows, hpass, hcent, fun seg => ?_⟩
    have hh : hard (codeG G) = true := by rw [hhard G hG]; exact decide_eq_true hg
    simp only [segmentAnswer, hh, if_true, ha]
  · intro G hG hng s
    have hh : hard (codeG G) = false := by rw [hhard G hG]; exact decide_eq_false hng
    simp only [segmentAnswer, hh, heasy G hG hng]
    rfl
  · intro answers
    by_cases hnil : answers = []
    · subst hnil
      simp [finishW]
    · have hne : answers.map (fun p => (codeG p.1, codeF p.2)) ≠ [] := by simpa using hnil
      simp only [finishW, if_neg hne]
      exact hfinish answers hnil
  · intro bits hbits
    rw [← frameWord_eq, hout bits hbits, List.length_map]
    refine getD_map_congr _ _ _ (fun xs hxs => ?_)
    have hQ : (queryList I.d I.facilities A.depth).map codeG ≠ [] := by
      simpa using queryList_ne_nil I.d I.facilities A.depth
    have hne : xs ≠ [] := collectWith_ne_nil _ hxs hQ
    simp only [finishW, if_neg hne]

open RoundingTable in
/-- **The output formula with the fixed state encoding.** As `FrameRun`, with the state words
`StateWord.stateWord` as the state code and rows `ticketTableOf (atomsW g t v)`. The atoms agree
with `StateWord.wordAtoms` on the executed rounds `t < rounds`, and are unconstrained at later
rounds. This is the shape of the Lean 4.34.1 conclusion of `samplerRun_frame_ticket`. -/
def StateFrameRun {ε : ℝ} (A : RandomAccuracy ε) (K : ℕ) (run : List Bool → List Bool) : Prop :=
  ∀ I : MetricInput,
    letI : MetricSpace (Fin I.n) := I.space
    letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
    let Q := queryList I.d I.facilities A.depth
    let R := A.plan.schedule.rounds
    let W := programBlockBits (2^A.plan.exponent) (scheduleWidth A.plan.schedule)
      I.encode.length
    let M := segLength A K I.encode.length
    ∃ (grids : I.BudgetedGrids A.plan) (codeG codeF : Finset (Fin I.n) → List Bool)
      (hard : List Bool → Bool) (easy : List Bool → List Bool)
      (atomsW : List Bool → ℕ → List Bool → List (ℚ × List Bool)) (a : List Bool → List Bool)
      (passW : List Bool → List Bool → Bool) (centersW : List Bool → List Bool → List Bool)
      (finishOf : List (List Bool × List Bool) → List Bool),
      (∀ G ∈ Q, hard (codeG G) = decide (HardRestriction I.clients I.facilities I.k G)) ∧
      (∀ G ∈ Q, ¬ HardRestriction I.clients I.facilities I.k G → easy (codeG G) = codeF ∅) ∧
      (∀ G ∈ Q, ∀ hg : HardRestriction I.clients I.facilities I.k G,
        let D := grids.build G hg
        let U := D.run
        let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) A.plan.schedule
          (A.plan.schedule.threshold A.plan.error)
        let Ld := dualValue U.clients G I.k (extendZero U.clients D.lp.α)
          (extendZero G D.lp.μ) D.lp.rent
        a (codeG G) = StateWord.stateWord U.initial ∧
        (∀ t < R, ∀ x : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent),
          atomsW (codeG G) t (StateWord.stateWord x) =
            StateWord.wordAtoms P t (StateWord.stateWord x)) ∧
        (∀ x : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent),
          passW (codeG G) (StateWord.stateWord x) =
            trialPass P I.d U.clients G I.k (A.plan.schedule.allowance A.plan.error)
              A.threshold Ld x) ∧
        (∀ x : State (Fin (grids.count G)) (Fin I.n) (2^A.plan.exponent),
          centersW (codeG G) (StateWord.stateWord x) = codeF (P.centers x))) ∧
      (∀ answers : List (Finset (Fin I.n) × Finset (Fin I.n)), answers ≠ [] →
        finishOf (answers.map (fun p => (codeG p.1, codeF p.2))) =
          mask (finishTable I.d I.clients I.facilities I.k A.depth
            (A.plan.schedule.allowance A.plan.error) answers)) ∧
      ∀ bits : List Bool, bits.length = seedLength A K I.encode.length →
        run (frameWord I.encode ++ bits) =
          ((collectWith (segmentAnswer hard easy (fun g t v => Ticket.ticketTableOf (atomsW g t v))
              a passW centersW (fun _ => R) (fun _ => W) (fun _ => K * Q.length))
            (Q.map codeG) (chunkRows M (Q.map codeG).length bits)).map finishOf).getD []

/-- The output formula with state words is an output formula with the state code `stateWord`. -/
theorem frameRun_of_stateFrame {ε : ℝ} (A : RandomAccuracy ε) (K : ℕ)
    (run : List Bool → List Bool) (h : StateFrameRun A K run) : FrameRun A K run := by
  intro I
  letI : MetricSpace (Fin I.n) := I.space
  letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
  obtain ⟨grids, codeG, codeF, hard, easy, atomsW, a, passW, centersW, finishOf,
    hhard, heasy, hplan, hfinish, hout⟩ := h I
  refine ⟨grids, codeG, codeF, fun _ => StateWord.stateWord, hard, easy,
    fun g t v => Ticket.ticketTableOf (atomsW g t v), a, passW, centersW, finishOf,
    hhard, heasy, fun G hG hg => ?_, hfinish, hout⟩
  obtain ⟨ha, hatoms, hpass, hcent⟩ := hplan G hG hg
  exact ⟨ha, Compose.rowsOf_ticketTable StateWord.stateWord _ _ (atomsW (codeG G))
    (fun t ht x => (hatoms t ht x).trans (StateWord.wordAtoms_stateWord _ t x)), hpass, hcent⟩

/-- **`SamplerRun` from the output formula with state words.** -/
theorem samplerRun_of_stateFrame {ε : ℝ} (A : RandomAccuracy ε) (K : ℕ)
    (run : List Bool → List Bool)
    (B : Turing.TM2ComputableInPolyTime bitEncoding bitEncoding run)
    (hfin : ∀ a, Finite (B.tm.Γ a)) (h : StateFrameRun A K run) :
    SamplerRun A K :=
  samplerRun_of_frame A K run B hfin (frameRun_of_stateFrame A K run h)

/-- **`RandomizedMetricKMeansTarget` from the sampler machine with state words.** If for each
accuracy there are accuracy data `A` and a number `K` of retries per query with
`3 ≤ K * A.success`, and a polynomial-time machine with finite tape alphabets whose output has the
formula `StateFrameRun A K`, then the project's randomized target holds. -/
theorem target_of_stateFrame
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (A : RandomAccuracy ε) (K : ℕ), 3 ≤ (K:ℝ) * A.success ∧
        ∃ (run : List Bool → List Bool)
          (B : Turing.TM2ComputableInPolyTime bitEncoding bitEncoding run),
          (∀ a, Finite (B.tm.Γ a)) ∧ StateFrameRun A K run) :
    RandomizedMetricKMeansTarget :=
  target_of_samplerRun fun ε hp => by
    obtain ⟨A, K, pay, run, B, hfin, hrun⟩ := h ε hp
    exact ⟨A, K, pay, samplerRun_of_stateFrame A K run B hfin hrun⟩

#print axioms queryList_ne_nil
#print axioms getD_map_congr
#print axioms samplerRun_of_frame
#print axioms frameRun_of_stateFrame
#print axioms samplerRun_of_stateFrame
#print axioms target_of_stateFrame

end KMeansRuntime.Sampler
