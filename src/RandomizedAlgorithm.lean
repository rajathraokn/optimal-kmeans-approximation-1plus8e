import RandomizedCalls
import OpenRandomTimeoutThird
namespace KMeansHistory
open KMeansBudget
open scoped BigOperators

/-- Executable sampling interface for a prepared restriction. Each retry
requests one sampled path through the conditional round laws. -/
def drawPlan {M : Type u → Type v} [Monad M] {σ X : Type u} [DecidableEq X] (draw : Law σ → M σ)
    (P : Plan X σ) (d : X → X → ℚ) (C G : Finset X) (k c fuel : ℕ) (β L : ℚ) : M (Option (Finset X)) := do
  let o ← retryWith (fun _ => samplePath draw P.startState P.step P.rounds)
    (trialPass P d C G k c β L) fuel
  pure (o.map P.centers)

def finishTable [LinearOrder X] (d : X → X → ℚ) (C F : Finset X) (k t c : ℕ)
    (answers : List (Finset X × Finset X)) :=
  qExact d C F (fun G => restrictedSelection C G k (fun z => (tableAnswer z answers).getD ∅)) k t c

def drawExact {M : Type u → Type v} [Monad M] {X : Type u} [LinearOrder X]
    (draw : Finset X → M (Option (Finset X))) (d : X → X → ℚ) (C F : Finset X) (k t c : ℕ) :
    M (Option (Finset X)) := do
  let answers ← collectAnswers draw (queryList d F t)
  pure (answers.map (finishTable d C F k t c))

theorem exists_supported_some (l : Law (Option X)) (pos : eventMass l Option.isNone < 1) :
    ∃ w x, (w,some x) ∈ l.atoms := by
  by_contra! h
  have cmp : 1 ≤ eventMass l Option.isNone := by
    conv_lhs => rw [←exp_const l 1]
    apply exp_mono
    intro e he
    cases v : e.2 with
    | none => simp
    | some x => exact False.elim (h e.1 x (by simpa only [←v] using he))
  linarith

end KMeansHistory
namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP KMeansBudget
open scoped Classical
noncomputable section
variable {ε : ℝ} [LinearOrder X] [MetricSpace X]
variable (A : RandomAccuracy ε) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (C F : Finset X) (k : ℕ) (labels : Finset X → Type*) [∀ G,LinearOrder (labels G)] [∀ G,Fintype (labels G)]
variable (build : ∀ G, HardRestriction C F k G →
  RestrictedGrid (labels G) X d C G k (2^A.plan.exponent) A.plan.error)

omit [∀ G,Fintype (labels G)] in
theorem sampleRestriction_is_drawPlan (G : Finset X) (hg : HardRestriction C F k G) (fuel : ℕ) :
    let U := (build G hg).run
    let D := build G hg
    let S := A.plan.schedule
    let b := S.threshold A.plan.error
    let P := U.orderedPlan d (U.geometry d metric) S b
    let L := dualValue U.clients G k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ) D.lp.rent
    @drawPlan Law lawMonad _ _ _ (blockLaw U.initial) P d U.clients G k (S.allowance A.plan.error) fuel A.threshold L =
      sampleRestriction A d metric C F k labels build fuel G := by
  intro U D S b P L
  simp only [sampleRestriction,dif_pos hg,drawPlan]
  change bind (retryLaw _ _ fuel) (fun u => start (u.map P.centers)) = _
  have law : @samplePath Law lawMonad _ (blockLaw U.initial) P.startState P.step P.rounds =
      @samplePath Law lawMonad _ (blockLaw U.initial) U.initial
        (fun r u => orderedRound u (U.geometry d metric) (S.clock r) (fun v g => pivotThreshold b v.active g)) S.rounds := rfl
  rw [law,show P = U.physicalPlan d metric S b from U.orderedPlan_eq d metric S b]


def exactLaw (fuel : ℕ) :=
  @drawExact Law lawMonad _ _ (sampleRestriction A d metric C F k labels build fuel)
    d C F k A.depth (A.plan.schedule.allowance A.plan.error)

theorem exact_timeout (hp : 0 < ε) (boxes : KMeansKernel.remaining) (K : ℕ) (pay : 3 ≤ K*A.success) :
    let m := (queryList d F A.depth).length
    eventMass (exactLaw A d metric C F k labels build (K*m)) Option.isNone ≤ 1/3 := by
  intro m
  let N := K*m
  let draw := sampleRestriction A d metric C F k labels build N
  let gs := queryList d F A.depth
  let law := collectLaw draw gs
  have eq : eventMass (exactLaw A d metric C F k labels build N) Option.isNone = eventMass law Option.isNone := by
    change expect (bind law (fun a => start (a.map (finishTable d C F k A.depth _)))) _ = _
    rw [tower]
    apply congrArg
    funext a
    cases a <;> simp [exp_start]
  rw [eq]
  apply (collect_timeout draw gs ((1-A.success)^N)
    (fun g _ => sampleRestriction_fails A d metric C F k labels build hp boxes N g)).trans
  apply random_timeout_third A.success (A.success_pos hp) (A.success_le_one hp) m N
  · have h := mul_le_mul_of_nonneg_right pay (show 0 ≤ (m:ℝ) by positivity)
    dsimp [N]
    push_cast
    linarith only [h]
  · exact random_retry_work _ _ (A.success_pos hp) (sub_nonneg.mpr (A.success_le_one hp)) le_rfl N

theorem exact_sound (hp : 0 < ε) (boxes : KMeansKernel.remaining) (fuel : ℕ) (w : ℚ) (T : Finset X)
    (hit : (w,some T) ∈ (exactLaw A d metric C F k labels build fuel).atoms)
    (O : Finset X) (sub : O ⊆ F) (ne : O.Nonempty) (card : O.card = k) :
    T ⊆ F ∧ T.card=k ∧ T.Nonempty ∧ (rationalCost d C T:ℝ) ≤ (1+8/Real.exp 1+ε)*rationalCost d C O := by
  let gs := queryList d F A.depth
  let draw := sampleRestriction A d metric C F k labels build fuel
  let c := A.plan.schedule.allowance A.plan.error
  let R (G V : Finset X) := HardRestriction C F k G → certifiedCenters d C G k c A.threshold V
  change _ ∈ (bind (collectLaw draw gs) (fun a => start (a.map (finishTable d C F k A.depth c)))).atoms at hit
  obtain ⟨parent,hp',child⟩ := List.mem_flatMap.mp hit
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp child
  have out : v.2 = some T := congrArg Prod.snd eq
  simp only [start,List.mem_cons,List.not_mem_nil,or_false] at hv
  rw [hv] at out
  cases pe : parent.2 with
  | none => simp [pe] at out
  | some answers =>
    have finished : finishTable d C F k A.depth c answers=T := by simpa [pe] using out
    have cert := collect_valid draw R (fun g wt x mem hard =>
      sampleRestriction_certifies A d metric C F k labels build fuel g hard wt x mem)
      gs answers ⟨parent.1,by simpa only [←pe] using hp'⟩
    have backup (G : Finset X) : ∃ V, R G V := by
      have fail := sampleRestriction_fails A d metric C F k labels build hp boxes 1 G
      rw [pow_one] at fail
      obtain ⟨wt,V,present⟩ := exists_supported_some _ (lt_of_le_of_lt fail (by linarith [A.success_pos hp]))
      exact ⟨V,fun hard => sampleRestriction_certifies A d metric C F k labels build 1 G hard wt V present⟩
    let get := fun G => (tableAnswer G answers).getD ∅
    let select := fun G => if G ∈ gs then get G else (backup G).choose
    have valid (G) (hard : HardRestriction C F k G) : certifiedCenters d C G k c A.threshold (select G) := by
      by_cases hg : G ∈ gs
      · obtain ⟨V,lookup,ok⟩ := cert G hg
        simpa only [select,if_pos hg,get,lookup,Option.getD_some] using ok hard
      · simpa only [select,if_neg hg] using (backup G).choose_spec hard
    have cmp := accepted_exact A hp d metric C F k select valid O sub ne card
    have same := qExact_on_queries d C F (fun G => restrictedSelection C G k get)
      (fun G => restrictedSelection C G k select) k A.depth c (fun G hG => by
        simp [restrictedSelection,select,show G ∈ gs from hG])
    rw [←finished]
    simpa only [finishTable,←same,get,c] using cmp

#print axioms exact_sound
#print axioms exact_timeout
end
end KMeansPhysicalCopies
