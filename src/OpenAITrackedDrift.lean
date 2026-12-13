import ActionDriftOfMoments
import OpenAIGraphCostTransfer
import KRVerifiedKernel
import PhysicalRates

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansRounding
open OAI.MetricKMedian.RationalPhysicalKernel (enumeration copyOrder)
open scoped Classical
noncomputable section
variable {m Δ : ℕ} {C J : Type}
local instance : LinearOrder (Copy (Fin m) Δ) := copyOrder

def actionSampler (S : State (Fin m) C Δ) (G : Graph (Fin m) Δ) (clock : Clock Δ)
    (ok : admissible S.active G) : ActionDrift.Sampler S.active G clock where
  law := actions clock S G
  moments := FullBranches.selected (input clock S G) clock.B clock.boost.2 (fun i hi => (ok i hi).1)

def trackedBranch (T : Tracked (Fin m) C Δ) (G : Graph (Fin m) Δ) (clock : Clock Δ)
    (price : C → Fin m → ℝ) (coef : C → Finset (Copy (Fin m) Δ) → ℝ) :=
  if ok : admissible T.phys.active G then
    bind (actions clock T.phys G) (fun w => start (trackAdvance T G ok clock.B w price coef))
  else start T

def tracked (geom : Geometry (Fin m)) (clock : Clock Δ) (threshold : State (Fin m) C Δ → Graph (Fin m) Δ → ℚ)
    (price : C → Fin m → ℝ) (coef : C → Finset (Copy (Fin m) Δ) → ℝ) (T : Tracked (Fin m) C Δ) :=
  bind (graphDistribution T.phys geom clock) fun G => trackedBranch T G (clock.withThreshold (threshold T.phys G)) price coef

theorem admissible_atom (S : State (Fin m) C Δ) (geom : Geometry (Fin m)) (clock : Clock Δ)
    (a) (ha : a ∈ (graphDistribution S geom clock).atoms) : admissible S.active a.2 :=
  ((openAIGraphLaw_spec S.active geom clock S.mass (enumeration S.active)).2.2.1 a ha).2.1

theorem projects (geom : Geometry (Fin m)) (clock : Clock Δ) (thr : State (Fin m) C Δ → Graph (Fin m) Δ → ℚ)
    (price : C → Fin m → ℝ) (coef : C → Finset (Copy (Fin m) Δ) → ℝ) (T : Tracked (Fin m) C Δ)
    (f : State (Fin m) C Δ → ℝ) :
    expect (tracked geom clock thr price coef T) (fun u => f u.phys) = expect (step geom clock thr T.phys) f := by
  rw [tracked,step,tower,tower]
  have agree (a) (ha : a ∈ (graphDistribution T.phys geom clock).atoms) :
      expect (trackedBranch T a.2 (clock.withThreshold (thr T.phys a.2)) price coef) (fun u => f u.phys) =
      expect (bind (actions clock T.phys a.2) (fun w => start (applyDraw T.phys (thr T.phys a.2) (a.2,w)))) f := by
    have ok := admissible_atom T.phys geom clock a ha
    rw [trackedBranch,dite_eq_left ok,tower,tower]
    simp only [exp_start,applyDraw_eq_advance T.phys a.2 ok (thr T.phys a.2)]
    rfl
  exact le_antisymm (exp_mono _ _ _ (fun a ha => (agree a ha).le))
    (exp_mono _ _ _ (fun a ha => (agree a ha).ge))

theorem tracked_drift [PseudoMetricSpace X] (geom : Geometry (Fin m)) (site : (Fin m) → X)
    (metric : ∀ i j, (geom.d i j:ℝ)=dist (site i) (site j)) (clock : Clock Δ)
    (threshold : State (Fin m) J Δ → Graph (Fin m) Δ → ℚ) (T : Tracked (Fin m) J Δ) (client : J → X) (j : J)
    (g t R ζ η H : ℝ) (hg : 0<g) (scale : g*(Δ:ℝ)=1) (ht : 0≤t) (r0 : 0≤R)
    (unit : oldMass g (T.alive j)≤1) (near : ∀ i ∈ T.alive j, dist (client j) (site i.1)^2≤R)
    (hz : 0≤ζ) (zmax : ζ≤1/2) (taper : |(clock.τ:ℝ)-(21/25*KMeansClock.slope (xclock t))|≤ζ)
    (hor : t+(clock.ℓ:ℝ) ≤ H) (hη : 0<η) (hℓ : 0<(clock.ℓ:ℝ))
    (tick : (clock.ℓ:ℝ) < tickLimit H η hη)
    (small : (13+1/g)*(((T.alive j).card*Δ:ℕ):ℝ)*(clock.p:ℝ)+(62+η)*(clock.ℓ:ℝ) ≤
      min 1 ((4*Real.exp (-1))*g/(1+1/g))) :
    let price := fun j f => dist (client j) (site f)^2
    let V := oldCost g (fun h => price j h.1) (T.alive j)
    let step := tracked geom clock threshold price (fun _ I => clockCoef t (oldMass g I)) T
    let ℓ := (clock.ℓ:ℝ)
    expect step (trackedValue (t+ℓ) g R (price j) j) ≤ trackedValue t g R (price j) j T+
      ℓ*((4*g+153*ζ)*V)+(η*ℓ*V+32*ℓ*V*(((T.alive j).card*Δ:ℕ):ℝ)*(clock.p:ℝ))+
        collisionAllowance Δ ((T.alive j).card*Δ) (clock.p:ℝ) (clock.φ:ℝ) R := by
  let price := fun j f => dist (client j) (site f)^2
  let I := T.alive j
  let A := T.phys.active
  let V := oldCost g (fun h : Copy (Fin m) Δ => price j h.1) I
  let ℓ := (clock.ℓ:ℝ)
  let b := physicalCap A (25*R) (price j)
  let L := graphDistribution T.phys geom clock
  let gen := fun G => fullGenerator A I G (price j) g (clockM t) (KMeansClock.B (xclock t)) b
  let err := (η*ℓ*V+32*ℓ*V*((I.card*Δ:ℕ):ℝ)*(clock.p:ℝ))+
    collisionAllowance Δ (I.card*Δ) (clock.p:ℝ) (clock.φ:ℝ) R
  let v := trackedValue t g R (price j) j T
  have live := (T.within j).trans (T.phys.lineage j)
  have bp : 0≤b := by
    apply Finset.le_min'
    intro a ha
    rcases Finset.mem_insert.mp ha with e|m
    · rw [e]; positivity
    · obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp m
      exact sq_nonneg _
  have ge := graph_estimate geom site metric clock T.phys I live (client j) g t b ζ hg scale ht unit bp hz zmax taper KReplay.verified_kernel
  let next : Tracked (Fin m) J Δ → ℝ := trackedValue (t+ℓ) g R (price j) j
  let cf := fun (_:J) (I : Finset (Copy (Fin m) Δ)) => clockCoef t (oldMass g I)
  let branch := fun G => trackedBranch T G (clock.withThreshold (threshold T.phys G)) price cf
  have graphwise : expect L (fun G => expect (branch G) next) ≤
      expect L (fun G => (v+ℓ*clockSlope t (oldMass g I)*V+err)+ℓ*gen G) := by
    apply exp_mono
    intro entry hentry
    let G := entry.2
    have ok := admissible_atom T.phys geom clock entry hentry
    let ck := clock.withThreshold (threshold T.phys G)
    have one := ActionDrift.conditional_drift A I G ck (actionSampler T.phys G ck ok) ok T.phys.mass live (price j) g R t η H hg scale r0
      (fun _ => sq_nonneg _) unit near ht hor hη hℓ tick small
    change expect (trackedBranch T G ck price cf) next ≤ _
    rw [trackedBranch,dite_eq_left ok,tower]
    simp_rw [exp_start]
    change expect _ (fun w => clockValue (t+ℓ) g (physicalCap (update A G ck.B w) (25*R) (price j))
      (fun i => price j i.1) (batchShadow A I G ck.B w (price j) (clockCoef t (oldMass g I)))) ≤ _
    change _ - v ≤ ℓ*(clockSlope t (oldMass g I)*V+gen G)+_+_ at one
    apply ((sub_le_iff_le_add.mp one)).trans_eq
    change ℓ*(clockSlope t (oldMass g I)*V+gen G)+(η*ℓ*V+32*ℓ*V*((I.card*Δ:ℕ):ℝ)*(clock.p:ℝ))+
      collisionAllowance Δ (I.card*Δ) (clock.p:ℝ) (clock.φ:ℝ) R+v =
        v+ℓ*clockSlope t (oldMass g I)*V+err+ℓ*gen G
    dsimp only [err]; ring
  rw [exp_add,exp_const,exp_mul] at graphwise
  have eq := graph_generator_eq T.phys geom clock I live (price j) g (clockM t) (KMeansClock.B (xclock t)) b
  have transferred : clockSlope t (oldMass g I)*V + expect L gen ≤ (4*g+153*ζ)*V := by
    rw [show expect L gen = _ from eq]
    exact ge
  have total := mul_le_mul_of_nonneg_left transferred hℓ.le
  change expect (bind L branch) next ≤ v+ℓ*((4*g+153*ζ)*V)+_+_
  rw [tower]
  dsimp only [err] at graphwise
  linarith only [graphwise,total]

#print axioms tracked_drift
#print axioms projects
end
end KMeansPhysicalCopies.GeneratedHistory
