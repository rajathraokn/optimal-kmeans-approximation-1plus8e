import RandomBitPath
import OrderedRound
import PreparedExact

namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP
open scoped Classical
noncomputable section

def baseRatio := 1+8/Real.exp 1

/-- All retry and search parameters are chosen before reading the metric. -/
structure RandomAccuracy (ε : ℝ) where
  plan : FixedAccuracy (ε/2)
  threshold : ℚ
  above : baseRatio+ε/4 < (threshold:ℝ)
  below : (threshold:ℝ) ≤ baseRatio+ε/2
  depth : ℕ
  depth_pos : 0 < depth
  budget : 5184*((plan.schedule.allowance plan.error):ℝ)*(1+(baseRatio+ε/2)+ε/2) ≤ (ε/2)*depth

theorem random_accuracy (ε : ℝ) (hp : 0 < ε) : Nonempty (RandomAccuracy ε) := by
  obtain ⟨E⟩ := fixed_accuracy (ε/2) (by linarith)
  obtain ⟨β,above,below⟩ := exists_rat_btwn (show baseRatio+ε/4 < baseRatio+ε/2 by linarith)
  let a := 5184*((E.schedule.allowance E.error):ℝ)*(1+(baseRatio+ε/2)+ε/2)
  obtain ⟨t,ht⟩ := exists_nat_gt (a/(ε/2))
  refine ⟨⟨E,β,above,below.le,t+1,Nat.succ_pos _,?_⟩⟩
  have b := (div_lt_iff₀ (by linarith : 0 < ε/2)).mp ht
  change a ≤ _
  push_cast
  linarith only [b,hp]

def RandomAccuracy.idealMass (A : RandomAccuracy ε) :=
  (1-(A.plan.error:ℝ))*(1-(baseRatio+ε/4)/(A.threshold:ℝ))

theorem RandomAccuracy.idealMass_pos (A : RandomAccuracy ε) (hp : 0 < ε) : 0 < A.idealMass := by
  have a : 0 < baseRatio := by unfold baseRatio; positivity
  have bp : 0 < (A.threshold:ℝ) := by linarith [A.above]
  apply mul_pos (sub_pos.mpr A.plan.small)
  exact sub_pos.mpr ((div_lt_one bp).mpr A.above)

/-- The factor for bounded fair-bit sampling is constant at fixed accuracy. -/
def RandomAccuracy.success (A : RandomAccuracy ε) := (1/2:ℝ)^A.plan.schedule.rounds*A.idealMass

theorem RandomAccuracy.success_pos (A : RandomAccuracy ε) (hp : 0 < ε) : 0 < A.success :=
  mul_pos (pow_pos (by norm_num) _) (A.idealMass_pos hp)

theorem RandomAccuracy.success_le_one (A : RandomAccuracy ε) (hp : 0 < ε) : A.success ≤ 1 := by
  have base : 0 < baseRatio := by unfold baseRatio; positivity
  have bp : 0 < (A.threshold:ℝ) := by linarith [A.above]
  have h := mul_le_mul_of_nonneg_left (show 1-(baseRatio+ε/4)/(A.threshold:ℝ) ≤ 1 by
    have : 0 ≤ (baseRatio+ε/4)/(A.threshold:ℝ) := by positivity
    linarith) (sub_pos.mpr A.plan.small).le
  have ideal : A.idealMass ≤ 1 := h.trans (by rw [mul_one]; linarith only [show (0:ℝ) < A.plan.error by exact_mod_cast A.plan.positive])
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num : (1/2:ℝ) ≤ 1)) (A.idealMass_pos hp).le).trans (by simpa using ideal)

variable {ε : ℝ} [LinearOrder X] [MetricSpace X] [LinearOrder Y] [Fintype Y]

/-- Probability on the sampled untracked physical state, with a threshold
expressed entirely in rational input and LP-certificate values. -/
theorem prepared_draw_mass (A : RandomAccuracy ε) (hp : 0 < ε)
    (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
    (C G : Finset X) (k : ℕ) (D : RestrictedGrid Y X d C G k (2^A.plan.exponent) A.plan.error)
    (hard : ¬(C ⊆ G ∧ C.card ≤ k)) (boxes : KMeansKernel.remaining) :
    let U := D.run
    let S := A.plan.schedule
    let g := A.plan.error
    let b := S.threshold g
    let L := dualValue U.clients G k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ) D.lp.rent
    let physical := U.physicalPlan d metric S b
    A.idealMass ≤ eventMass (orderedRun U.initial (U.geometry d metric) S.clock b S.rounds)
      (trialPass physical d U.clients G k (S.allowance g) A.threshold L) := by
  intro U S g b L physical
  let w := U.restriction d metric G k D.lp S g A.plan.positive le_rfl D.inside D.start
    D.floor D.floor_nonneg D.floor_bound D.grid boxes
  have sep (i j : X) (e : d i j = 0) : i=j := dist_eq_zero.mp (by rw [←metric,e]; simp)
  have val := assignment_positive d U.clients G k D.lp sep (by change ¬(D.run.clients ⊆ G ∧ D.run.clients.card ≤ k); rw [D.clients]; exact hard)
  have objective : dualValue U.clients G k w.α w.μ w.rent = L := rfl
  have base : 0 < baseRatio := by unfold baseRatio; positivity
  have bp : 0 < A.threshold := by
    have q : 0 < (A.threshold:ℝ) := by linarith [A.above]
    exact_mod_cast q
  have h := trialPass_mass (U.plan d metric S b) d U.clients G k (S.allowance g) A.threshold
    (baseRatio+ε/4) bp (by exact_mod_cast A.plan.positive.le) A.plan.small w (by rw [objective]; exact val) (by
      have r := A.plan.tolerance
      convert r using 1; unfold baseRatio; ring)
  rw [objective] at h
  apply h.trans_eq
  rw [orderedRun_eq]
  exact tracked_projects_run (U.geometry d metric) S.clock (fun _ u G' => heavyThreshold b u.active G')
    U.price S.coefficient (initialTracked U.initial) S.rounds
    (fun u => if trialPass physical d U.clients G k (S.allowance g) A.threshold L u then 1 else 0)

/-- Every returned collection of accepted restriction samples gives an
exact-k solution at the requested approximation, for every comparison set. -/
theorem accepted_exact (A : RandomAccuracy ε) (hp : 0 < ε) (d : X → X → ℚ)
    (metric : ∀ i j, (d i j:ℝ)=dist i j) (C F : Finset X) (k : ℕ)
    (select : Finset X → Finset X)
    (pass : ∀ G, HardRestriction C F k G → ∃ α μ rent,
      dualCheck d C G α μ rent = true ∧ (select G).Nonempty ∧ select G ⊆ G ∧
      (select G).card ≤ k+A.plan.schedule.allowance A.plan.error ∧
      rationalCost d C (select G) ≤ A.threshold*dualValue C G k α μ rent)
    (O : Finset X) (oF : O ⊆ F) (ne : O.Nonempty) (card : O.card=k) :
    let S := qExact d C F (fun G => restrictedSelection C G k select) k A.depth (A.plan.schedule.allowance A.plan.error)
    S ⊆ F ∧ S.card=k ∧ S.Nonempty ∧ (rationalCost d C S:ℝ) ≤
      (1+8/Real.exp 1+ε)*(rationalCost d C O:ℝ) := by
  apply rational_from_selection d metric C F O k _ _ ε hp A.depth_pos A.budget select _ oF ne card
  intro G sub big hard keep
  obtain ⟨α,μ,rent,dual,ns,ss,sz,cost⟩ := pass G ⟨sub,big,hard⟩
  refine ⟨ns,ss,sz,?_⟩
  have bound := dual_correct d C G O k α μ rent dual keep card.le ne
  have base : 0 < baseRatio := by unfold baseRatio; positivity
  have bp : 0 ≤ (A.threshold:ℝ) := by linarith [A.above]
  have low : (rationalCost d C (select G):ℝ) ≤ (A.threshold:ℝ)*rationalCost d C O := by
    exact_mod_cast cost.trans (mul_le_mul_of_nonneg_left bound (show 0 ≤ A.threshold by exact_mod_cast bp))
  exact low.trans (mul_le_mul_of_nonneg_right A.below (by exact_mod_cast rationalCost_nonneg d C O))

#print axioms prepared_draw_mass
#print axioms accepted_exact
end
end KMeansPhysicalCopies
