import OpenAITrackedHorizon
import OpenAIGeneratedTerminal
import RandomizedExact

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansLP KMeansCountLaw
open scoped Classical
noncomputable section
variable {m Δ : ℕ} [LinearOrder X] [PseudoMetricSpace X]
variable (U : PreparedRun (Fin m) X Δ) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (S : Schedule Δ h)

def preparedPlan (b : ℚ) :=
  GeneratedHistory.plan (U.geometry d metric) U.site S.clock b S.rounds U.initial U.clients
    (U.radius d) U.fallback U.price S.coefficient
private theorem initialValue {F X : Type*} (s : State F X Δ) (j : X) (g B : ℝ) (price : F → ℝ)
    (mass : oldMass g (s.old j)=1) :
    trackedValue 0 g B price j (initialTracked s) =
      KMeansAccumulation.initialCoefficient * oldCost g (fun i => price i.1) (s.old j) := by
  simp only [trackedValue,initialTracked,clockValue,mass,clockCoef,xclock,neg_zero,Real.exp_zero,
    sub_self,mul_zero,zero_mul,add_zero,KMeansClock.A,KMeansClock.clock_initial]


set_option maxHeartbeats 1200000 in
def clientWitness (b : ℚ) (floor : ℝ) (hf : 0≤floor)
    (j : X) (hj : j ∈ U.clients) :
    ClientWitness (preparedPlan U d metric S b) (fun u => (clientCost d j ((preparedPlan U d metric S b).centers u):ℝ))
      (U.initialCost j) floor h := by
  let g := 1/(Δ:ℝ)
  let ℓ := (S.ℓ:ℝ)
  let R := (U.radius d j:ℝ)
  let geom := U.geometry d metric
  let thresh := fun (_:ℕ) (u : State (Fin m) X Δ) G => heavyThreshold b u.active G
  have dp := (S.clock 0).positive
  have d0 : (0:ℝ)<Δ := by exact_mod_cast dp
  have gp : 0<g := by dsimp [g]; positivity
  have scale : g*(Δ:ℝ)=1 := one_div_mul_cancel d0.ne'
  have lr : 0<ℓ := by dsimp [ℓ]; exact_mod_cast S.tick_pos
  have zr : (0:ℝ)<S.ζ := by exact_mod_cast S.z_pos
  have fr : (0:ℝ)<S.φ := by exact_mod_cast S.boost_pos
  have eta := S.eta_pos
  have gm (i f : Fin m) : (geom.d i f:ℝ)=dist (U.site i) (U.site f) := metric _ _
  have rs := U.radius_spec d metric dp j hj
  have near (j : X) (mem : j ∈ U.clients) := (U.radius_spec d metric dp j mem).2.1
  have mass : oldMass g (U.initial.old j)=1 := by rw [oldMass,U.size j hj]; exact scale
  let V := U.initialCost j
  have vn : 0≤V := Finset.sum_nonneg fun _ _ => mul_nonneg gp.le (sq_nonneg _)
  let pot : ℕ → Tracked (Fin m) X Δ → ℝ := fun (r:ℕ) => trackedValue ((r:ℝ)*ℓ) g (R^2) (U.price j) j
  let alive := fun (_:ℕ) (u : Tracked (Fin m) X Δ) => oldMass g (u.alive j)
  refine ⟨pot,alive,ℓ,S.Λ,Δ,R^2,valueRate Δ g S.ζ S.η ℓ,radiusRate Δ S.φ ℓ,vn,sq_nonneg _,
    ⟨by dsimp [valueRate]; positivity,by dsimp [radiusRate]; positivity⟩,
    by dsimp [ℓ]; exact_mod_cast S.tick_upper,S.horizon.2,S.horizon.1,
    rs.2.2.trans (le_add_of_nonneg_right hf),?_,mass.le,?_,?_,?_,S.value_error,S.floor_error⟩
  · dsimp only [pot,preparedPlan,GeneratedHistory.plan]
    simp only [Nat.cast_zero,zero_mul]
    exact initialValue U.initial j g (R^2) (U.price j) mass
  · intro r hr entry reach
    have hist := history_invariant geom U.site gm S.clock thresh U.initial U.price S.coefficient j j
      (U.radius d j) (U.size j hj) (near j hj) r entry reach
    have sub := (entry.2.within j).trans hist.1
    have card := (Finset.card_le_card sub).trans_eq (U.size j hj)
    have old : oldCost g (fun i : Copy (Fin m) Δ => dist j (U.site i.1)^2) (entry.2.alive j)≤V :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => mul_nonneg gp.le (sq_nonneg _))
    have cl (i) (hi : i ∈ entry.2.alive j) : dist j (U.site i.1)^2≤R^2 :=
      pow_le_pow_left₀ dist_nonneg (near j hj i (sub hi)) _
    have limit := horizon_tick S.rounds r ℓ (S.Λ+1) lr.le hr S.horizon.2.2
    have dr := uniform_drift geom U.site gm (S.clock r) (thresh r) entry.2 id j g ((r:ℝ)*ℓ) (R^2) S.ζ S.η
      (S.Λ+1) V gp scale (by positivity) (sq_nonneg _) card cl old zr.le
      (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr S.z_max) (S.taper r) (by rwa [S.fixed_tick])
      eta (by rw [S.fixed_tick]; exact lr) (by rw [S.fixed_tick]; exact S.clock_fine)
      (by rw [S.fixed_tick]; exact S.step_small)
    dsimp only at dr
    change expect _ (trackedValue (Δ:=Δ) (((r+1:ℕ):ℝ)*ℓ) g (R^2) (U.price j) j) ≤ _
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,S.fixed_tick,S.fixed_boost] at dr ⊢
    exact dr
  · intro r _ entry _
    have surv := marked_survival geom (S.clock r) (thresh r) U.price (S.coefficient r) entry.2 j
    rw [S.fixed_tick] at surv
    change expect _ (fun u : Tracked (Fin m) X Δ => g*((u.alive j).card:ℝ)) ≤ (1-ℓ/2)*(g*((entry.2.alive j).card:ℝ))
    rw [exp_mul]
    exact (mul_le_mul_of_nonneg_left surv gp.le).trans_eq (by ring)
  · exact terminal_bound geom U.site gm S.clock b S.rounds U.initial U.clients (U.radius d)
      U.fallback id S.coefficient d metric dp U.size near j hj ((S.rounds:ℝ)*ℓ) R (by positivity) rs.1 le_rfl

def restriction (U : PreparedRun (Fin m) X Δ) (d : X → X → ℚ)
    (metric : ∀ i j, (d i j:ℝ)=dist i j) (G : Finset X) (k : ℕ)
    (W : Assignment (fun (j:U.clients) (i:G) => d j i) k)
    (S : Schedule Δ h) (γ : ℚ) (gp : 0<γ) (gh : (γ:ℝ)≤h)
    (inside : ∀ f, U.site f ∈ G) (start : U.initial.active.card≤k*Δ+3)
    (floor : ℝ) (fn : 0≤floor)
    (fb : U.clients.card*floor ≤ h*(dualValue U.clients G k
      (extendZero U.clients W.α) (extendZero G W.μ) W.rent:ℝ))
    (grid : ∑ j ∈ U.clients, U.initialCost j ≤
      (1+h)*∑ j ∈ U.clients, max (fraction d U.clients G k W j:ℝ) floor)
    :
    RestrictionWitness (preparedPlan U d metric S (S.threshold γ)) d U.clients G k (S.allowance γ) h := by
  let b := S.threshold γ
  let δ := countRisk Δ b S.ℓ S.φ
  let bad := badAt (fun v : Tracked (Fin m) X Δ => v.phys.active.card) U.initial.active.card (copyAllowance Δ b)
  have dp := (S.clock 0).positive
  have countBound := threshold_choice Δ S.rounds dp γ S.ℓ S.φ gp S.tick_pos S.boost_pos
  have bpos : 0<b := countBound.1
  have br : (0:ℝ)<b := by exact_mod_cast bpos
  have lp : (0:ℝ)<S.ℓ := by exact_mod_cast S.tick_pos
  have fp : (0:ℝ)<S.φ := by exact_mod_cast S.boost_pos
  refine ⟨extendZero U.clients W.α,extendZero G W.μ,W.rent,U.initialCost,
    fun j => (fraction d U.clients G k W j:ℝ),floor,δ,bad,assignment_dual d U.clients G k W,
    assignment_nonneg d U.clients G k W,fn,?_,?_,grid,fb,by dsimp [δ,countRisk]; positivity,
    countBound.2.trans gh,?_,?_,?_,fun j hj => clientWitness U d metric S b floor fn j hj⟩
  · simpa only [Rat.cast_sum] using (Rat.cast_le (K:=ℝ)).mpr (assignment_floor_bound d U.clients G k W)
  · intro j _
    simpa only [Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr (fraction_nonneg d U.clients G k W j)
  · change decide (U.initial.active.card+0*copyAllowance Δ b<U.initial.active.card)=false
    simp
  · intro r _ entry _ good
    have escape := GeneratedHistory.escape (U.geometry d metric) (S.clock r) b bpos r U.initial.active.card
      entry.2 U.price (S.coefficient r) (S.positive_prob r)
      (by rw [S.fixed_boost]; exact S.boost_pos) (by rw [S.fixed_tick]; exact S.tick_pos)
      (by rw [S.fixed_boost]; exact S.count_small r) good
    simp only [S.fixed_tick,S.fixed_boost] at escape ⊢
    exact escape
  · intro entry _ good
    exact plan_terminal (U.geometry d metric) U.site S.clock b S.rounds U.initial U.clients
      (U.radius d) U.fallback U.price S.coefficient G k inside start id dp U.size
      (fun j hj => (U.radius_spec d metric dp j hj).2.1) entry.2 good


#print axioms clientWitness
#print axioms restriction
end
end KMeansPhysicalCopies.GeneratedHistory
