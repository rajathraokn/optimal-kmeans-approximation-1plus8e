import OpenAITrackedDrift
import OpenAIHistoryCount
import PreparedRestriction
namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansRounding KMeansCompletion KMeansCountLaw
open OAI.MetricKMedian.RationalPhysicalKernel (enumeration copyOrder)
open scoped Classical
noncomputable section
variable {m Δ : ℕ} {J : Type}
local instance : LinearOrder (Copy (Fin m) Δ) := copyOrder

theorem projects_run (geom : Geometry (Fin m)) (clock : ℕ → Clock Δ)
    (thr : ℕ → State (Fin m) J Δ → Graph (Fin m) Δ → ℚ) (price : J → Fin m → ℝ)
    (coef : ℕ → J → Finset (Copy (Fin m) Δ) → ℝ) (T : Tracked (Fin m) J Δ)
    (r : ℕ) (f : State (Fin m) J Δ → ℝ) :
    expect (run T (fun r => tracked geom (clock r) (thr r) price (coef r)) r) (fun u => f u.phys) =
      expect (run T.phys (fun r => step geom (clock r) (thr r)) r) f := by
  induction r generalizing f with
  | zero => simp [run,exp_start]
  | succ r ih => rw [run,run,tower,tower]; simp_rw [projects]; exact ih (fun s => expect (step geom (clock r) (thr r) s) f)

/-- Count the marked survivors by running the same physical update with
their pre-round subset as the lineage. The action law reads only the active set. -/
theorem marked_survival (geom : Geometry (Fin m)) (clock : Clock Δ)
    (thr : State (Fin m) J Δ → Graph (Fin m) Δ → ℚ) (price : J → Fin m → ℝ)
    (coef : J → Finset (Copy (Fin m) Δ) → ℝ) (T : Tracked (Fin m) J Δ) (j : J) :
    expect (tracked geom clock thr price coef T) (fun u => ((u.alive j).card:ℝ)) ≤
      (1-(clock.ℓ:ℝ)/2)*((T.alive j).card:ℝ) := by
  let S : State (Fin m) J Δ := ⟨T.phys.active,T.alive,T.phys.mass,fun c => (T.within c).trans (T.phys.lineage c)⟩
  let b := fun (_ : State (Fin m) J Δ) G => thr T.phys G
  apply le_trans _ (one_step geom clock S b j)
  rw [tracked,step,tower,tower]
  apply exp_mono (graphDistribution T.phys geom clock)
  intro a ha
  have ok := admissible_atom T.phys geom clock a ha
  rw [trackedBranch,dite_eq_left ok,tower,tower]
  simp only [exp_start,applyDraw_eq_advance S a.2 ok (b S a.2)]
  apply exp_mono (actions clock T.phys a.2)
  intro w _
  exact_mod_cast Finset.card_le_card (batch_lineage T.phys.active (T.alive j) a.2 (thr T.phys a.2) w.2 (price j) (coef j (T.alive j)))
theorem uniform_drift [PseudoMetricSpace X] (geom : Geometry (Fin m)) (site : (Fin m) → X)
    (metric : ∀ i j, (geom.d i j:ℝ)=dist (site i) (site j)) (clock : Clock Δ)
    (threshold : State (Fin m) J Δ → Graph (Fin m) Δ → ℚ) (T : Tracked (Fin m) J Δ) (client : J → X) (j : J)
    (g t R ζ η H V₀ : ℝ) (hg : 0<g) (scale : g*(Δ:ℝ)=1) (ht : 0≤t) (r0 : 0≤R)
    (card : (T.alive j).card≤Δ) (near : ∀ i ∈ T.alive j, dist (client j) (site i.1)^2≤R)
    (initial : oldCost g (fun h => dist (client j) (site h.1)^2) (T.alive j) ≤ V₀)
    (hz : 0≤ζ) (zmax : ζ≤1/2) (taper : |(clock.τ:ℝ)-(21/25*KMeansClock.slope (xclock t))|≤ζ)
    (hor : t+(clock.ℓ:ℝ) ≤ H) (hη : 0<η) (hℓ : 0<(clock.ℓ:ℝ))
    (tick : (clock.ℓ:ℝ) < tickLimit H η hη)
    (small : (13+1/g)*(Δ:ℝ)^2*(2*(clock.ℓ:ℝ))+(62+η)*(clock.ℓ:ℝ) ≤
      min 1 ((4*Real.exp (-1))*g/(1+1/g))) :
    let price := fun j f => dist (client j) (site f)^2
    let ℓ := (clock.ℓ:ℝ)
    let step := tracked geom clock threshold price (fun _ I => clockCoef t (oldMass g I)) T
    expect step (trackedValue (t+ℓ) g R (price j) j) ≤ trackedValue t g R (price j) j T+
      ℓ*(valueRate Δ g ζ η ℓ*V₀ + radiusRate Δ (clock.φ:ℝ) ℓ*R) := by
  let I := T.alive j
  let V := oldCost g (fun h : Copy (Fin m) Δ => dist (client j) (site h.1)^2) I
  let ℓ := (clock.ℓ:ℝ)
  let t0 := trackedValue t g R (fun f => dist (client j) (site f)^2) j T
  have vn : 0≤V := Finset.sum_nonneg fun _ _ => mul_nonneg hg.le (sq_nonneg _)
  have pn : (0:ℝ)≤clock.p := by exact_mod_cast clock.nonnegative
  have nc : I.card*Δ ≤ Δ^2 := by simpa [pow_two] using Nat.mul_le_mul_right Δ card
  have ncR : ((I.card*Δ:ℕ):ℝ)≤(Δ:ℝ)^2 := by exact_mod_cast nc
  have pp := probability_le clock
  have unit : oldMass g I≤1 := (mul_le_mul_of_nonneg_left (by exact_mod_cast card : (I.card:ℝ) ≤ Δ) hg.le).trans_eq scale
  have step := tracked_drift geom site metric clock threshold T client j g t R ζ η H hg scale ht r0 unit near
    hz zmax taper hor hη hℓ tick (le_trans (by gcongr) small)
  apply step.trans
  have co := collision_uniform clock _ nc R r0
  have term : 32*ℓ*V*((I.card*Δ:ℕ):ℝ)*(clock.p:ℝ) ≤ 32*ℓ*V*(Δ:ℝ)^2*(2*ℓ) := by gcongr
  have pos : 0≤valueRate Δ g ζ η ℓ := by dsimp [valueRate,ℓ]; positivity
  have swap := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left initial pos) hℓ.le
  change t0+ℓ*((4*g+153*ζ)*V)+(η*ℓ*V+32*ℓ*V*((I.card*Δ:ℕ):ℝ)*(clock.p:ℝ))+_ ≤
    t0+ℓ*(valueRate Δ g ζ η ℓ*V₀+radiusRate Δ (clock.φ:ℝ) ℓ*R)
  change ℓ*(valueRate Δ g ζ η ℓ*V) ≤ ℓ*(valueRate Δ g ζ η ℓ*V₀) at swap
  dsimp only [valueRate] at swap ⊢
  linarith only [term,swap,co]
theorem escape (geom : Geometry (Fin m)) (clock : Clock Δ) (b : ℚ) (bp : 0<b) (r initial : ℕ)
    (T : Tracked (Fin m) J Δ) (price : J → Fin m → ℝ) (coef : J → Finset (Copy (Fin m) Δ) → ℝ)
    (pp : 0<clock.p) (fp : 0<clock.φ) (lp : 0<clock.ℓ) (small : 8*clock.p*(Δ:ℚ)^2 ≤ clock.φ)
    (good : badAt (fun s : Tracked (Fin m) J Δ => s.phys.active.card) initial (copyAllowance Δ b) r T = false) :
    expect (tracked geom clock (fun s G => heavyThreshold b s.active G) price coef T)
      (fun u => if badAt (fun s : Tracked (Fin m) J Δ => s.phys.active.card) initial (copyAllowance Δ b) (r+1) u then 1 else 0) ≤ countRisk Δ b clock.ℓ clock.φ := by
  apply (bad_next_le _ _ _ _ _ _ good).trans
  let f := fun u : State (Fin m) J Δ => if T.phys.active.card+copyAllowance Δ b < u.active.card then (1:ℝ) else 0
  change expect _ (fun u : Tracked (Fin m) J Δ => f u.phys) ≤ _
  rw [projects]
  have hb := count_step geom clock T.phys b bp pp fp lp small
  have hn : 0 ≤ countRisk Δ b clock.ℓ clock.φ := by unfold countRisk; positivity
  exact hb.trans (by linarith)

#print axioms marked_survival
#print axioms uniform_drift
#print axioms escape
end
end KMeansPhysicalCopies.GeneratedHistory
