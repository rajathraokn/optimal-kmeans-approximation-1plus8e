import OpenAIUniformBlockBudget
import OpenAIStateDecode
import OpenAIComputedMetricGuarantee
import ClaudeThresholdBridge

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansLP KMeansBudget KMeansRuntime KMeansRuntime.StateWord KMeansRuntime.Sampler GraphFromState
open scoped Classical
noncomputable section
variable {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε) (D : I.BudgetedGrids A.plan)
  (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)

def generatedPlan : Plan (Fin I.n) (KMeansPhysicalCopies.State (Fin (D.count G)) (Fin I.n) (2^A.plan.exponent)) :=
  letI : MetricSpace (Fin I.n) := I.space
  let U := (D.build G hg).run
  let S := A.plan.schedule
  let P := U.physicalPlan I.d (fun _ _ => rfl) S (S.threshold A.plan.error)
  { P with step := fun r u => (roundInput I A D G hg r u).physicalStep (S.threshold A.plan.error) }

def generatedRows (r : ℕ) (word : List Bool) :=
  let P := generatedPlan I A D G hg
  let u := decodeState P.startState word
  let x := roundInput I A D G hg r u
  let b := A.plan.schedule.threshold A.plan.error
  Ticket.ticketTableOf (x.request.val.successors (2^A.plan.exponent) b.num.toNat b.den)

theorem generatedRows_spec (r : ℕ) (u) : generatedRows I A D G hg r (stateWord u) =
    codedTable stateWord ((generatedPlan I A D G hg).step r u) := by
  let x := roundInput I A D G hg r u
  let b := A.plan.schedule.threshold A.plan.error
  simp only [generatedRows,decodeState_word]
  change Ticket.ticketTableOf (x.request.val.successors _ _ _) = codedTable stateWord (x.physicalStep b)
  rw [←x.successor_atoms b (Threshold.threshold_pos A).le,Compose.codedTable_eq_ticketTableOf]

def dualBound :=
  letI : MetricSpace (Fin I.n) := I.space
  let grid := D.build G hg
  dualValue grid.run.clients G I.k (extendZero grid.run.clients grid.lp.α) (extendZero G grid.lp.μ) grid.lp.rent

def hardSegment (fuel W : ℕ) (bits : List Bool) : Option (List Bool) :=
  letI : MetricSpace (Fin I.n) := I.space
  let P := generatedPlan I A D G hg
  let dec := decodeState P.startState
  let pass := trialPass P I.d (D.build G hg).run.clients G I.k (A.plan.schedule.allowance A.plan.error) A.threshold (dualBound I A D G hg)
  (retryPaths (generatedRows I A D G hg) (stateWord P.startState) (stateWord P.startState) (fun w => pass (dec w))
    (attemptRows W P.rounds fuel bits)).map (fun w => mask (P.centers (dec w)))

def segment (G : Finset (Fin I.n)) (fuel W : ℕ) (bits : List Bool) :=
  if hg : HardRestriction I.clients I.facilities I.k G then hardSegment I A D G hg fuel W bits else some (mask (∅ : Finset (Fin I.n)))

theorem segment_law (G : Finset (Fin I.n)) (fuel M : ℕ) (H : Option (List Bool) → ℝ)
    (fits : fuel*(A.plan.schedule.rounds*(blockPolynomial A).eval I.encode.length) ≤ M) :
    letI : MetricSpace (Fin I.n) := I.space
    let W := (blockPolynomial A).eval I.encode.length
    (∑ r : Fin M → Bool, H (segment I A D G fuel W (List.ofFn r)))/(2:ℝ)^M =
      expect (generatedCall A I.d (fun _ _ => rfl) I.clients I.facilities I.k D.count D.build fuel G)
        (fun o => H (o.map mask)) := by
  let : MetricSpace (Fin I.n) := I.space
  let W := (blockPolynomial A).eval I.encode.length
  by_cases hg : HardRestriction I.clients I.facilities I.k G
  · let P := generatedPlan I A D G hg
    let b := A.plan.schedule.threshold A.plan.error
    let c := A.plan.schedule.allowance A.plan.error
    let L := dualBound I A D G hg
    let pass := trialPass P I.d (D.build G hg).run.clients G I.k c A.threshold L
    simp only [segment,dite_eq_left hg,generatedCall]
    exact drawPlan_law_option_lt stateWord mask P.startState P I.d (D.build G hg).run.clients G I.k c fuel A.threshold L
      (generatedRows I A D G hg) (fun t _ u => generatedRows_spec I A D G hg t u) W
      (fun r hr u => round_width I A D G hg r hr u (Threshold.threshold_pos A).le)
      (fun w => pass (decodeState P.startState w)) (fun u => congrArg pass (decodeState_word _ u))
      (fun w => mask (P.centers (decodeState P.startState w))) (fun u => by rw [decodeState_word]) H M fits
  · simp only [segment,generatedCall,dite_eq_right hg,exp_start,Option.map_some,Finset.sum_const,
      Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp

#print axioms generatedRows_spec
#print axioms segment_law
end
end KMeansPhysicalCopies.GeneratedHistory
