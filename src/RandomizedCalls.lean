import RandomQueries
import OrderedSelection
namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP KMeansBudget
open scoped Classical
noncomputable section

def certifiedCenters [DecidableEq X] (d : X → X → ℚ) (C G : Finset X) (k c : ℕ) (β : ℚ) (T : Finset X) :=
  ∃ α μ rent, dualCheck d C G α μ rent = true ∧ T.Nonempty ∧ T ⊆ G ∧ T.card ≤ k+c ∧
    rationalCost d C T ≤ β*dualValue C G k α μ rent

variable {ε : ℝ} [LinearOrder X] [MetricSpace X]
variable (A : RandomAccuracy ε) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (C F : Finset X) (k : ℕ) (labels : Finset X → Type*) [∀ G,LinearOrder (labels G)] [∀ G,Fintype (labels G)]
variable (build : ∀ G, HardRestriction C F k G →
  RestrictedGrid (labels G) X d C G k (2^A.plan.exponent) A.plan.error)

/-- One actual finite-fuel restriction call. The same loop applies to a
streaming implementation of the conditional transition sampler. -/
def sampleRestriction (fuel : ℕ) (G : Finset X) : Law (Option (Finset X)) :=
  if hg : HardRestriction C F k G then
    let D := build G hg
    let U := D.run
    let S := A.plan.schedule
    let b := S.threshold A.plan.error
    let P := U.physicalPlan d metric S b
    let L := dualValue U.clients G k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ) D.lp.rent
    let states := @samplePath Law lawMonad _ (blockLaw U.initial) U.initial
      (fun r u => orderedRound u (U.geometry d metric) (S.clock r) (fun v g => pivotThreshold b v.active g)) S.rounds
    bind (retryLaw states (trialPass P d U.clients G k (S.allowance A.plan.error) A.threshold L) fuel)
      (fun o => start (o.map P.centers))
  else start (some ∅)

theorem sampleRestriction_fails (hp : 0 < ε) (boxes : KMeansKernel.remaining) (fuel : ℕ) (G : Finset X) :
    eventMass (sampleRestriction A d metric C F k labels build fuel G) Option.isNone ≤ (1-A.success)^fuel := by
  by_cases hg : HardRestriction C F k G
  · let D := build G hg
    let U := D.run
    let S := A.plan.schedule
    let b := S.threshold A.plan.error
    let P := U.physicalPlan d metric S b
    let L := dualValue U.clients G k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ) D.lp.rent
    let states := @samplePath Law lawMonad _ (blockLaw U.initial) U.initial
      (fun r u => orderedRound u (U.geometry d metric) (S.clock r) (fun v g => pivotThreshold b v.active g)) S.rounds
    let accept := trialPass P d U.clients G k (S.allowance A.plan.error) A.threshold L
    have mass := prepared_draw_mass A hp d metric C G k D hg.2.2 boxes
    let observe := fun u => if accept u then (1:ℝ) else 0
    have dom := bitPath_dominates U.initial U.initial
      (fun r u => orderedRound u (U.geometry d metric) (S.clock r) (fun v g => pivotThreshold b v.active g))
      S.rounds observe (fun u => by dsimp [observe]; split <;> norm_num)
    have prob : A.success ≤ eventMass states accept :=
      (mul_le_mul_of_nonneg_left mass (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) _)).trans dom
    have eq : eventMass (sampleRestriction A d metric C F k labels build fuel G) Option.isNone =
        eventMass (retryLaw states accept fuel) Option.isNone := by
      simp only [sampleRestriction,dif_pos hg,eventMass,tower,exp_start]
      apply congrArg
      funext o
      cases o <;> rfl
    rw [eq,retry_miss]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (eventMass_bounds states accept).2) (sub_le_sub_left prob 1) _
  · simp only [sampleRestriction,dif_neg hg,eventMass,exp_start,Option.isNone_some,Bool.false_eq_true,if_false]
    exact pow_nonneg (sub_nonneg.mpr (A.success_le_one hp)) _

omit [∀ G,Fintype (labels G)] in
theorem sampleRestriction_certifies (fuel : ℕ) (G : Finset X) (hg : HardRestriction C F k G)
    (w : ℚ) (T : Finset X)
    (hit : (w,some T) ∈ (sampleRestriction A d metric C F k labels build fuel G).atoms) :
    certifiedCenters d C G k (A.plan.schedule.allowance A.plan.error) A.threshold T := by
  let D := build G hg
  let U := D.run
  let S := A.plan.schedule
  let b := S.threshold A.plan.error
  let P := U.physicalPlan d metric S b
  let L := dualValue U.clients G k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ) D.lp.rent
  let accept := trialPass P d U.clients G k (S.allowance A.plan.error) A.threshold L
  let states := @samplePath Law lawMonad _ (blockLaw U.initial) U.initial
      (fun r u => orderedRound u (U.geometry d metric) (S.clock r) (fun v g => pivotThreshold b v.active g)) S.rounds
  change _ ∈ (sampleRestriction A d metric C F k labels build fuel G).atoms at hit
  rw [sampleRestriction,dif_pos hg] at hit
  obtain ⟨parent,hp,atChild⟩ := List.mem_flatMap.mp hit
  obtain ⟨child,hc,eq⟩ := List.mem_map.mp atChild
  have outcome : child.2 = some T := congrArg Prod.snd eq
  have mem : child ∈ (start (parent.2.map P.centers)).atoms := hc
  simp only [start,List.mem_cons,List.not_mem_nil,or_false] at mem
  rw [mem] at outcome
  cases pe : parent.2 with
  | none => simp [pe] at outcome
  | some u =>
    have pass := retry_accepted states accept fuel u ⟨parent.1,by simpa only [←pe] using hp⟩
    obtain ⟨ok,cost⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨ne,sub,size⟩ := of_decide_eq_true ok
    have target : P.centers u = T := by simpa [pe] using outcome
    have ans : certifiedCenters d U.clients G k (S.allowance A.plan.error) A.threshold T := by
      rw [←target]
      exact ⟨_,_,_,assignment_dual d U.clients G k D.lp,ne,sub,size,of_decide_eq_true cost⟩
    simpa only [U,D.clients] using ans

end
end KMeansPhysicalCopies
