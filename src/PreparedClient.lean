import PhysicalSchedule
import PreparedRadius
import ExactFromRounds

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped Classical
noncomputable section

variable [LinearOrder F] [LinearOrder X] [PseudoMetricSpace X]
variable (U : PreparedRun F X Δ) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (S : Schedule Δ h)

def PreparedRun.price (j : X) (f : F) := dist j (U.site f)^2

def Schedule.coefficient (r : ℕ) (_ : X) (I : Finset (Copy F Δ)) :=
  clockCoef ((r:ℝ)*(S.ℓ:ℝ)) (oldMass (1/(Δ:ℝ)) I)

def PreparedRun.plan (b : ℚ) : Plan X (Tracked F X Δ) :=
  completedPlan (U.geometry d metric) U.site S.clock b S.rounds U.initial U.clients
    (U.radius d) U.fallback U.price S.coefficient

private theorem initialValue {F X : Type*} (s : State F X Δ) (j : X) (g B : ℝ) (price : F → ℝ)
    (mass : oldMass g (s.old j)=1) :
    trackedValue 0 g B price j (initialTracked s) =
      KMeansAccumulation.initialCoefficient * oldCost g (fun i => price i.1) (s.old j) := by
  simp only [trackedValue,initialTracked,clockValue,mass,clockCoef,xclock,neg_zero,Real.exp_zero,
    sub_self,mul_zero,zero_mul,add_zero,KMeansClock.A,KMeansClock.clock_initial]

set_option maxHeartbeats 1200000 in
/-- All client-side obligations refer to the same finite history law, including
the final physical centers selected from that history. -/
def PreparedRun.clientWitness (b : ℚ) (floor : ℝ) (hf : 0≤floor)
    (j : X) (hj : j ∈ U.clients) (boxes : KMeansKernel.remaining) :
    ClientWitness (U.plan d metric S b) (fun u => (clientCost d j ((U.plan d metric S b).centers u):ℝ))
      (U.initialCost j) floor h := by
  let g := 1/(Δ:ℝ)
  let ℓ := (S.ℓ:ℝ)
  let R := (U.radius d j:ℝ)
  let geom := U.geometry d metric
  let thresh := fun (_:ℕ) (u : State F X Δ) G => heavyThreshold b u.active G
  have dp := (S.clock 0).positive
  have d0 : (0:ℝ)<Δ := by exact_mod_cast dp
  have gp : 0<g := by dsimp [g]; positivity
  have scale : g*(Δ:ℝ)=1 := one_div_mul_cancel d0.ne'
  have lr : 0<ℓ := by dsimp [ℓ]; exact_mod_cast S.tick_pos
  have zr : (0:ℝ)<S.ζ := by exact_mod_cast S.z_pos
  have fr : (0:ℝ)<S.φ := by exact_mod_cast S.boost_pos
  have eta := S.eta_pos
  have gm (i f : F) : (geom.d i f:ℝ)=dist (U.site i) (U.site f) := metric _ _
  have rs := U.radius_spec d metric dp j hj
  have near (j : X) (mem : j ∈ U.clients) := (U.radius_spec d metric dp j mem).2.1
  have mass : oldMass g (U.initial.old j)=1 := by rw [oldMass,U.size j hj]; exact scale
  let V := U.initialCost j
  have vn : 0≤V := Finset.sum_nonneg fun _ _ => mul_nonneg gp.le (sq_nonneg _)
  let pot : ℕ → Tracked F X Δ → ℝ := fun (r:ℕ) => trackedValue ((r:ℝ)*ℓ) g (R^2) (U.price j) j
  let alive := fun (_:ℕ) (u : Tracked F X Δ) => oldMass g (u.alive j)
  refine ⟨pot,alive,ℓ,S.Λ,Δ,R^2,valueRate Δ g S.ζ S.η ℓ,radiusRate Δ S.φ ℓ,vn,sq_nonneg _,
    ⟨by dsimp [valueRate]; positivity,by dsimp [radiusRate]; positivity⟩,
    by dsimp [ℓ]; exact_mod_cast S.tick_upper,S.horizon.2,S.horizon.1,
    rs.2.2.trans (le_add_of_nonneg_right hf),?_,mass.le,?_,?_,?_,S.value_error,S.floor_error⟩
  · dsimp only [pot,PreparedRun.plan,completedPlan]
    simp only [Nat.cast_zero,zero_mul]
    exact initialValue U.initial j g (R^2) (U.price j) mass
  · intro r hr entry reach
    have hist := protected_history geom U.site gm S.clock thresh U.initial U.price S.coefficient j j
      (U.radius d j) (U.size j hj) (near j hj) r entry reach
    have sub := (entry.2.within j).trans hist.1
    have card := (Finset.card_le_card sub).trans_eq (U.size j hj)
    have old : oldCost g (fun i : Copy F Δ => dist j (U.site i.1)^2) (entry.2.alive j)≤V :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => mul_nonneg gp.le (sq_nonneg _))
    have cl (i) (hi : i ∈ entry.2.alive j) : dist j (U.site i.1)^2≤R^2 :=
      pow_le_pow_left₀ dist_nonneg (near j hj i (sub hi)) _
    have limit := horizon_tick S.rounds r ℓ (S.Λ+1) lr.le hr S.horizon.2.2
    have dr := step_uniform geom U.site gm (S.clock r) (thresh r) entry.2 id j g ((r:ℝ)*ℓ) (R^2) S.ζ S.η
      (S.Λ+1) V gp scale (by positivity) (sq_nonneg _) card cl old zr.le
      (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr S.z_max) (S.taper r) (by rwa [S.fixed_tick])
      eta (by rw [S.fixed_tick]; exact lr) (by rw [S.fixed_tick]; exact S.clock_fine)
      (by rw [S.fixed_tick]; exact S.step_small) boxes
    dsimp only at dr
    change expect _ (trackedValue (Δ:=Δ) (((r+1:ℕ):ℝ)*ℓ) g (R^2) (U.price j) j) ≤ _
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,S.fixed_tick,S.fixed_boost] at dr ⊢
    exact dr
  · intro r _ entry _
    have surv := tracked_survival geom (S.clock r) (thresh r) U.price (S.coefficient r) entry.2 j
    rw [S.fixed_tick] at surv
    change expect _ (fun u : Tracked F X Δ => g*((u.alive j).card:ℝ)) ≤ (1-ℓ/2)*(g*((entry.2.alive j).card:ℝ))
    rw [exp_mul]
    exact (mul_le_mul_of_nonneg_left surv gp.le).trans_eq (by ring)
  · exact reached_terminal geom U.site gm S.clock b S.rounds U.initial U.clients (U.radius d)
      U.fallback id S.coefficient d metric dp U.size near j hj ((S.rounds:ℝ)*ℓ) R (by positivity) rs.1 le_rfl

#print axioms PreparedRun.clientWitness
end
end KMeansPhysicalCopies
