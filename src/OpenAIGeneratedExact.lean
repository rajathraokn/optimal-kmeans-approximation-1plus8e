import OpenAIPreparedRestriction
import OpenAIGeneratedSeed
import RandomizedAlgorithm
import RandomBitPath
import RandomTicketDraw
import PivotCount
import PhysicalSelection
import RationalAlgorithm
import Mathlib.Tactic
import FiniteHistory
import PivotLaw
import PivotDenominators
import KRVerifiedKernel
import Lean.Util.CollectAxioms

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansLP KMeansBudget
open scoped Classical
noncomputable section
variable {ε : ℝ} [LinearOrder X] [MetricSpace X]

def round (S : State (Fin m) X Δ) (geom : Geometry (Fin m)) (clock : Clock Δ) (b : ℚ) :=
  step geom clock (fun v g => pivotThreshold b v.active g) S

theorem prepared_mass (A : RandomAccuracy ε) (hp : 0 < ε)
    (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
    (C G : Finset X) (k : ℕ) (D : RestrictedGrid (Fin m) X d C G k (2^A.plan.exponent) A.plan.error)
    (hard : ¬(C ⊆ G ∧ C.card ≤ k)) :
    let U := D.run
    let S := A.plan.schedule
    let g := A.plan.error
    let b := S.threshold g
    let L := dualValue U.clients G k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ) D.lp.rent
    let physical := U.physicalPlan d metric S b
    A.idealMass ≤ eventMass (run U.initial (fun r u => round u (U.geometry d metric) (S.clock r) b) S.rounds)
      (trialPass physical d U.clients G k (S.allowance g) A.threshold L) := by
  intro U S g b L physical
  let w := restriction U d metric G k D.lp S g A.plan.positive le_rfl D.inside D.start
    D.floor D.floor_nonneg D.floor_bound D.grid
  have sep (i j : X) (e : d i j = 0) : i=j := dist_eq_zero.mp (by rw [←metric,e]; simp)
  have val := assignment_positive d U.clients G k D.lp sep (by change ¬(D.run.clients ⊆ G ∧ D.run.clients.card ≤ k); rw [D.clients]; exact hard)
  have objective : dualValue U.clients G k w.α w.μ w.rent = L := rfl
  have base : 0 < baseRatio := by unfold baseRatio; positivity
  have bp : 0 < A.threshold := by
    have q : 0 < (A.threshold:ℝ) := by linarith [A.above]
    exact_mod_cast q
  have h := trialPass_mass (preparedPlan U d metric S b) d U.clients G k (S.allowance g) A.threshold
    (baseRatio+ε/4) bp (by exact_mod_cast A.plan.positive.le) A.plan.small w (by rw [objective]; exact val) (by
      have r := A.plan.tolerance
      convert r using 1; unfold baseRatio; ring)
  rw [objective] at h
  apply h.trans_eq
  simp only [round,pivotThreshold_eq]
  exact projects_run (U.geometry d metric) S.clock (fun _ u G' => heavyThreshold b u.active G')
    U.price S.coefficient (initialTracked U.initial) S.rounds
    (fun u => if trialPass physical d U.clients G k (S.allowance g) A.threshold L u then 1 else 0)


variable (A : RandomAccuracy ε) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (C F : Finset X) (k : ℕ) (labels : Finset X → ℕ)
variable (build : ∀ G, HardRestriction C F k G →
  RestrictedGrid (Fin (labels G)) X d C G k (2^A.plan.exponent) A.plan.error)
def generatedCall (fuel : ℕ) (G : Finset X) : Law (Option (Finset X)) :=
  if hg : HardRestriction C F k G then
    let D := build G hg
    let U := D.run
    let S := A.plan.schedule
    let b := S.threshold A.plan.error
    let P := U.physicalPlan d metric S b
    let L := dualValue U.clients G k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ) D.lp.rent
    let states := @samplePath Law lawMonad _ (blockLaw U.initial) U.initial
      (fun r u => round u (U.geometry d metric) (S.clock r) b) S.rounds
    bind (retryLaw states (trialPass P d U.clients G k (S.allowance A.plan.error) A.threshold L) fuel)
      (fun o => start (o.map P.centers))
  else start (some ∅)

theorem generatedCall_fails (hp : 0 < ε) (fuel : ℕ) (G : Finset X) :
    eventMass (generatedCall A d metric C F k labels build fuel G) Option.isNone ≤ (1-A.success)^fuel := by
  by_cases hg : HardRestriction C F k G
  · let D := build G hg
    let U := D.run
    let S := A.plan.schedule
    let b := S.threshold A.plan.error
    let P := U.physicalPlan d metric S b
    let L := dualValue U.clients G k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ) D.lp.rent
    let states := @samplePath Law lawMonad _ (blockLaw U.initial) U.initial
      (fun r u => round u (U.geometry d metric) (S.clock r) b) S.rounds
    let accept := trialPass P d U.clients G k (S.allowance A.plan.error) A.threshold L
    have mass := prepared_mass A hp d metric C G k D hg.2.2
    let observe := fun u => if accept u then (1:ℝ) else 0
    have dom := bitPath_dominates U.initial U.initial
      (fun r u => round u (U.geometry d metric) (S.clock r) b)
      S.rounds observe (fun u => by dsimp [observe]; split <;> norm_num)
    have prob : A.success ≤ eventMass states accept :=
      (mul_le_mul_of_nonneg_left mass (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) _)).trans dom
    have eq : eventMass (generatedCall A d metric C F k labels build fuel G) Option.isNone =
        eventMass (retryLaw states accept fuel) Option.isNone := by
      simp only [generatedCall,dite_eq_left hg,eventMass,tower,exp_start]
      apply congrArg
      funext o
      cases o <;> rfl
    rw [eq,retry_miss]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (eventMass_bounds states accept).2) (sub_le_sub_left prob 1) _
  · simp only [generatedCall,dite_eq_right hg,eventMass,exp_start,Option.isNone_some,Bool.false_eq_true,ite_false]
    exact pow_nonneg (sub_nonneg.mpr (A.success_le_one hp)) _

theorem generatedCall_certifies (fuel : ℕ) (G : Finset X) (hg : HardRestriction C F k G)
    (w : ℚ) (T : Finset X)
    (hit : (w,some T) ∈ (generatedCall A d metric C F k labels build fuel G).atoms) :
    certifiedCenters d C G k (A.plan.schedule.allowance A.plan.error) A.threshold T := by
  let D := build G hg
  let U := D.run
  let S := A.plan.schedule
  let b := S.threshold A.plan.error
  let P := U.physicalPlan d metric S b
  let L := dualValue U.clients G k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ) D.lp.rent
  let accept := trialPass P d U.clients G k (S.allowance A.plan.error) A.threshold L
  let states := @samplePath Law lawMonad _ (blockLaw U.initial) U.initial
      (fun r u => round u (U.geometry d metric) (S.clock r) b) S.rounds
  change _ ∈ (generatedCall A d metric C F k labels build fuel G).atoms at hit
  rw [generatedCall,dite_eq_left hg] at hit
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

def generatedLaw (fuel : ℕ) :=
  @drawExact Law lawMonad _ _ (generatedCall A d metric C F k labels build fuel)
    d C F k A.depth (A.plan.schedule.allowance A.plan.error)

theorem generated_timeout (hp : 0 < ε) (K : ℕ) (pay : 3 ≤ K*A.success) :
    let m := (queryList d F A.depth).length
    eventMass (generatedLaw A d metric C F k labels build (K*m)) Option.isNone ≤ 1/3 := by
  intro m
  let N := K*m
  let draw := generatedCall A d metric C F k labels build N
  let gs := queryList d F A.depth
  let law := collectLaw draw gs
  have eq : eventMass (generatedLaw A d metric C F k labels build N) Option.isNone = eventMass law Option.isNone := by
    change expect (bind law (fun a => start (a.map (finishTable d C F k A.depth _)))) _ = _
    rw [tower]
    apply congrArg
    funext a
    cases a <;> simp [exp_start]
  rw [eq]
  apply (collect_timeout draw gs ((1-A.success)^N)
    (fun g _ => generatedCall_fails A d metric C F k labels build hp N g)).trans
  apply random_timeout_third A.success (A.success_pos hp) (A.success_le_one hp) m N
  · have h := mul_le_mul_of_nonneg_right pay (show 0 ≤ (m:ℝ) by positivity)
    dsimp [N]
    push_cast
    linarith only [h]
  · exact random_retry_work _ _ (A.success_pos hp) (sub_nonneg.mpr (A.success_le_one hp)) le_rfl N

theorem generated_sound (hp : 0 < ε) (fuel : ℕ) (w : ℚ) (T : Finset X)
    (hit : (w,some T) ∈ (generatedLaw A d metric C F k labels build fuel).atoms)
    (O : Finset X) (sub : O ⊆ F) (ne : O.Nonempty) (card : O.card = k) :
    T ⊆ F ∧ T.card=k ∧ T.Nonempty ∧ (rationalCost d C T:ℝ) ≤ (1+8/Real.exp 1+ε)*rationalCost d C O := by
  let gs := queryList d F A.depth
  let draw := generatedCall A d metric C F k labels build fuel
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
      generatedCall_certifies A d metric C F k labels build fuel g hard wt x mem)
      gs answers ⟨parent.1,by simpa only [←pe] using hp'⟩
    have backup (G : Finset X) : ∃ V, R G V := by
      have fail := generatedCall_fails A d metric C F k labels build hp 1 G
      rw [pow_one] at fail
      obtain ⟨wt,V,present⟩ := exists_supported_some _ (lt_of_le_of_lt fail (by linarith [A.success_pos hp]))
      exact ⟨V,fun hard => generatedCall_certifies A d metric C F k labels build 1 G hard wt V present⟩
    let get := fun G => (tableAnswer G answers).getD ∅
    let select := fun G => if G ∈ gs then get G else (backup G).choose
    have valid (G) (hard : HardRestriction C F k G) : certifiedCenters d C G k c A.threshold (select G) := by
      by_cases hg : G ∈ gs
      · obtain ⟨V,lookup,ok⟩ := cert G hg
        simpa only [select,ite_eq_left hg,get,lookup,Option.getD_some] using ok hard
      · simpa only [select,ite_eq_right hg] using (backup G).choose_spec hard
    have cmp := accepted_exact A hp d metric C F k select valid O sub ne card
    have same := qExact_on_queries d C F (fun G => restrictedSelection C G k get)
      (fun G => restrictedSelection C G k select) k A.depth c (fun G hG => by
        simp [restrictedSelection,select,show G ∈ gs from hG])
    rw [←finished]
    simpa only [finishTable,←same,get,c] using cmp


#print axioms generated_sound
#print axioms generated_timeout
end
end KMeansPhysicalCopies.GeneratedHistory
