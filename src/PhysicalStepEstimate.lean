import PhysicalZeroDrift
import PhysicalConditionalDrift
import ReachedRounds

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped BigOperators Classical
noncomputable section

def trackedValue (t g R : ℝ) (price : F → ℝ) (j : J) (T : Tracked F J Δ) : ℝ :=
  clockValue t g (physicalCap T.phys.active (25*R) price)
    (fun h => price h.1) (T.alive j)

theorem graph_estimate [SamplingOrder F] [PseudoMetricSpace X] (geom : Geometry F) (site : F → X)
    (metric : ∀ i j, (geom.d i j:ℝ)=dist (site i) (site j)) (clock : Clock Δ)
    (state : State F J Δ) (I : Finset (Copy F Δ)) (live : I ⊆ state.active)
    (client : X) (g t b ζ : ℝ) (hg : 0<g) (scale : g*(Δ:ℝ)=1) (ht : 0≤t)
    (unit : oldMass g I≤1) (hb : 0≤b) (hz : 0≤ζ) (zmax : ζ≤1/2)
    (taper : |(clock.τ:ℝ)-(21/25*KMeansClock.slope (xclock t))|≤ζ)
    (boxes : KMeansKernel.remaining) :
    let price := fun f => dist client (site f)^2
    let V := oldCost g (fun h => price h.1) I
    let B := KMeansClock.B (xclock t)
    let L := asHistory (graphLaw state geom clock) (graphOK state geom clock).1
    clockSlope t (oldMass g I)*V + expect L (fun G => fullGenerator state.active I G price g (clockM t) B b)
      ≤ (4*g+153*ζ)*V := by
  let c := fun h : Copy F Δ => dist client (site h.1)^2
  have vn : 0≤oldCost g c I := Finset.sum_nonneg fun i _ => mul_nonneg hg.le (sq_nonneg _)
  rcases vn.eq_or_lt with z | p
  · have hh := physical_zero_generator geom site metric clock state I live client g t b hg scale unit z.symm
    dsimp only
    change clockSlope t _*oldCost g c I+_ ≤ _*oldCost g c I
    simpa only [z.symm,mul_zero,zero_add] using hh
  · have hh := physical_positive_generator geom site metric clock state I live client g t b ζ hg scale ht unit hb hz zmax taper boxes p
    have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (clock_ranges t ht).2.2.2 hg.le) vn
    apply hh.trans
    change _*g*oldCost g c I+_≤_*oldCost g c I
    linarith only [le]

/-- Expected cost drift of one implemented step. The heavy threshold may depend
on the state and on the sampled graph. All branches use the same physical law. -/
theorem tracked_step_estimate [SamplingOrder F] [PseudoMetricSpace X] (geom : Geometry F) (site : F → X)
    (metric : ∀ i j, (geom.d i j:ℝ)=dist (site i) (site j)) (clock : Clock Δ)
    (threshold : State F J Δ → Graph F Δ → ℚ) (T : Tracked F J Δ) (client : J → X) (j : J)
    (g t R ζ η H : ℝ) (hg : 0<g) (scale : g*(Δ:ℝ)=1) (ht : 0≤t) (r0 : 0≤R)
    (unit : oldMass g (T.alive j)≤1) (near : ∀ i ∈ T.alive j, dist (client j) (site i.1)^2≤R)
    (hz : 0≤ζ) (zmax : ζ≤1/2) (taper : |(clock.τ:ℝ)-(21/25*KMeansClock.slope (xclock t))|≤ζ)
    (hor : t+(clock.ℓ:ℝ) ≤ H) (hη : 0<η) (hℓ : 0<(clock.ℓ:ℝ))
    (tick : (clock.ℓ:ℝ) < tickLimit H η hη)
    (small : (13+1/g)*(((T.alive j).card*Δ:ℕ):ℝ)*(clock.p:ℝ)+(62+η)*(clock.ℓ:ℝ) ≤
      min 1 ((4*Real.exp (-1))*g/(1+1/g))) (boxes : KMeansKernel.remaining) :
    let price := fun j f => dist (client j) (site f)^2
    let V := oldCost g (fun h => price j h.1) (T.alive j)
    let step := trackedStep geom clock threshold price (fun _ I => clockCoef t (oldMass g I)) T
    let ℓ := (clock.ℓ:ℝ)
    expect step (trackedValue (t+ℓ) g R (price j) j) ≤ trackedValue t g R (price j) j T+
      ℓ*((4*g+153*ζ)*V)+(η*ℓ*V+32*ℓ*V*(((T.alive j).card*Δ:ℕ):ℝ)*(clock.p:ℝ))+
        collisionAllowance Δ ((T.alive j).card*Δ) (clock.p:ℝ) (clock.φ:ℝ) R := by
  let price := fun j f => dist (client j) (site f)^2
  let I := T.alive j
  let A := T.phys.active
  let V := oldCost g (fun h : Copy F Δ => price j h.1) I
  let ℓ := (clock.ℓ:ℝ)
  let b := physicalCap A (25*R) (price j)
  let L := asHistory (graphLaw T.phys geom clock) (graphOK T.phys geom clock).1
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
  have ge := graph_estimate geom site metric clock T.phys I live (client j) g t b ζ hg scale ht unit bp hz zmax taper boxes
  let next : Tracked F J Δ → ℝ := trackedValue (t+ℓ) g R (price j) j
  let cf := fun (_:J) (I : Finset (Copy F Δ)) => clockCoef t (oldMass g I)
  let branch := fun G => trackBranch T G (clock.withThreshold (threshold T.phys G)) price cf
  have graphwise : expect L (fun G => expect (branch G) next) ≤
      expect L (fun G => (v+ℓ*clockSlope t (oldMass g I)*V+err)+ℓ*gen G) := by
    apply exp_mono
    intro entry hentry
    let G := entry.2
    have ok := (graphOK T.phys geom clock).2 entry hentry
    let ck := clock.withThreshold (threshold T.phys G)
    have one := conditional_drift A I G ck ok T.phys.mass live (price j) g R t η H hg scale r0
      (fun _ => sq_nonneg _) unit near ht hor hη hℓ tick small
    change expect (trackBranch T G ck price cf) next ≤ _
    rw [trackBranch,dite_eq_left ok,tower]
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
  change clockSlope t (oldMass g I)*V + expect L gen ≤ (4*g+153*ζ)*V at ge
  have total := mul_le_mul_of_nonneg_left ge hℓ.le
  change expect (bind L branch) next ≤ v+ℓ*((4*g+153*ζ)*V)+_+_
  rw [tower]
  dsimp only [err] at graphwise
  linarith only [graphwise,total]

#print axioms tracked_step_estimate
end
end KMeansPhysicalCopies
