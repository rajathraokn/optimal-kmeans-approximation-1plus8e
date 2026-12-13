import PreparedClient
import LPRestricted

namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP KMeansCountLaw
open scoped Classical
noncomputable section

def Schedule.threshold (S : Schedule Δ h) (γ : ℚ) : ℚ :=
  γ*S.ℓ*S.φ^2/(48*(Δ:ℚ)^4*(S.rounds+1))

def Schedule.allowance (S : Schedule Δ h) (γ : ℚ) : ℕ :=
  3+S.rounds*copyAllowance Δ (S.threshold γ)

variable [Fintype F] [LinearOrder F] [LinearOrder X] [PseudoMetricSpace X]

/-- Initial data from the rational assignment LP and the prepared copy grid
produce the entire restricted witness, including its opening-count tail. -/
def PreparedRun.restriction (U : PreparedRun F X Δ) (d : X → X → ℚ)
    (metric : ∀ i j, (d i j:ℝ)=dist i j) (G : Finset X) (k : ℕ)
    (W : Assignment (fun (j:U.clients) (i:G) => d j i) k)
    (S : Schedule Δ h) (γ : ℚ) (gp : 0<γ) (gh : (γ:ℝ)≤h)
    (inside : ∀ f, U.site f ∈ G) (start : U.initial.active.card≤k*Δ+3)
    (floor : ℝ) (fn : 0≤floor)
    (fb : U.clients.card*floor ≤ h*(dualValue U.clients G k
      (extendZero U.clients W.α) (extendZero G W.μ) W.rent:ℝ))
    (grid : ∑ j ∈ U.clients, U.initialCost j ≤
      (1+h)*∑ j ∈ U.clients, max (fraction d U.clients G k W j:ℝ) floor)
    (boxes : KMeansKernel.remaining) :
    RestrictionWitness (U.plan d metric S (S.threshold γ)) d U.clients G k (S.allowance γ) h := by
  let b := S.threshold γ
  let δ := countRisk Δ b S.ℓ S.φ
  let bad := badAt (fun v : Tracked F X Δ => v.phys.active.card) U.initial.active.card (copyAllowance Δ b)
  have dp := (S.clock 0).positive
  have countBound := threshold_choice Δ S.rounds dp γ S.ℓ S.φ gp S.tick_pos S.boost_pos
  have bpos : 0<b := countBound.1
  have br : (0:ℝ)<b := by exact_mod_cast bpos
  have lp : (0:ℝ)<S.ℓ := by exact_mod_cast S.tick_pos
  have fp : (0:ℝ)<S.φ := by exact_mod_cast S.boost_pos
  refine ⟨extendZero U.clients W.α,extendZero G W.μ,W.rent,U.initialCost,
    fun j => (fraction d U.clients G k W j:ℝ),floor,δ,bad,assignment_dual d U.clients G k W,
    assignment_nonneg d U.clients G k W,fn,?_,?_,grid,fb,by dsimp [δ,countRisk]; positivity,
    countBound.2.trans gh,?_,?_,?_,fun j hj => U.clientWitness d metric S b floor fn j hj boxes⟩
  · simpa only [Rat.cast_sum] using (Rat.cast_le (K:=ℝ)).mpr (assignment_floor_bound d U.clients G k W)
  · intro j _
    simpa only [Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr (fraction_nonneg d U.clients G k W j)
  · change decide (U.initial.active.card+0*copyAllowance Δ b<U.initial.active.card)=false
    simp
  · intro r _ entry _ good
    have escape := tracked_escape (U.geometry d metric) (S.clock r) b bpos r U.initial.active.card
      entry.2 U.price (S.coefficient r) (S.positive_prob r)
      (by rw [S.fixed_boost]; exact S.boost_pos) (by rw [S.fixed_tick]; exact S.tick_pos)
      (by rw [S.fixed_boost]; exact S.count_small r) good
    simp only [S.fixed_tick,S.fixed_boost] at escape ⊢
    exact escape
  · intro entry _ good
    exact plan_terminal (U.geometry d metric) U.site S.clock b S.rounds U.initial U.clients
      (U.radius d) U.fallback U.price S.coefficient G k inside start id dp U.size
      (fun j hj => (U.radius_spec d metric dp j hj).2.1) entry.2 good

#print axioms PreparedRun.restriction
end
end KMeansPhysicalCopies
