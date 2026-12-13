import PhysicalStepEstimate
import Accuracy

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped BigOperators Classical
noncomputable section

def valueRate (Δ : ℕ) (g ζ η ℓ : ℝ) := 4*g+153*ζ+η+64*(Δ:ℝ)^2*ℓ
def radiusRate (Δ : ℕ) (φ ℓ : ℝ) := 650*(Δ:ℝ)^4*(φ+ℓ)

theorem probability_le (clock : Clock Δ) : (clock.p:ℝ) ≤ 2*(clock.ℓ:ℝ) := by
  have one : (1:ℚ)≤Δ := by exact_mod_cast clock.positive
  have ld := mul_le_mul_of_nonneg_left one clock.nonnegative
  rw [mul_one,clock.rate] at ld
  exact_mod_cast ld

theorem collision_uniform (clock : Clock Δ) (n : ℕ) (size : n≤Δ^2) (R : ℝ) (rn : 0≤R) :
    collisionAllowance Δ n (clock.p:ℝ) (clock.φ:ℝ) R ≤
      (clock.ℓ:ℝ)*radiusRate Δ (clock.φ:ℝ) clock.ℓ*R := by
  let D := (Δ:ℝ)
  let l := (clock.ℓ:ℝ)
  let f := (clock.φ:ℝ)
  have dn : 1≤D := by dsimp [D]; exact_mod_cast clock.positive
  have ln : 0≤l := by dsimp [l]; exact_mod_cast clock.tick
  have fn : 0≤f := by dsimp [f]; exact_mod_cast clock.boost.1
  have pn : (0:ℝ)≤clock.p := by exact_mod_cast clock.nonnegative
  have nN : (n:ℝ)≤D^2 := by dsimp [D]; exact_mod_cast size
  have pp := probability_le clock
  have D2 : D^2≤D^4 := pow_le_pow_right₀ dn (by decide)
  have tail : 38*D^2*f ≤ 650*D^4*f := by
    apply mul_le_mul_of_nonneg_right _ fn
    nlinarith only [D2,sq_nonneg (D^2)]
  have lterm : 646*D^4*l ≤ 650*D^4*l := by gcongr; norm_num
  calc
    _ ≤ (38*R)*(D^2)*((D^2*(2*l)^2+(2*l)*f)/2)+(3/2:ℝ)*(38*R)*(D^2)^2*((5/2:ℝ)*(2*l)^2) := by
      unfold collisionAllowance
      gcongr
    _ = l*R*(646*D^4*l+38*D^2*f) := by ring
    _ ≤ l*R*(650*D^4*l+650*D^4*f) := mul_le_mul_of_nonneg_left (add_le_add lterm tail) (mul_nonneg ln rn)
    _ = _ := by dsimp [radiusRate,D,l,f]; ring

/-- Uniform rates depend on precision and Δ, independently of the input
metric, client, number of sites, and reached graph. -/
theorem step_uniform [SamplingOrder F] [PseudoMetricSpace X] (geom : Geometry F) (site : F → X)
    (metric : ∀ i j, (geom.d i j:ℝ)=dist (site i) (site j)) (clock : Clock Δ)
    (threshold : State F J Δ → Graph F Δ → ℚ) (T : Tracked F J Δ) (client : J → X) (j : J)
    (g t R ζ η H V₀ : ℝ) (hg : 0<g) (scale : g*(Δ:ℝ)=1) (ht : 0≤t) (r0 : 0≤R)
    (card : (T.alive j).card≤Δ) (near : ∀ i ∈ T.alive j, dist (client j) (site i.1)^2≤R)
    (initial : oldCost g (fun h => dist (client j) (site h.1)^2) (T.alive j) ≤ V₀)
    (hz : 0≤ζ) (zmax : ζ≤1/2) (taper : |(clock.τ:ℝ)-(21/25*KMeansClock.slope (xclock t))|≤ζ)
    (hor : t+(clock.ℓ:ℝ) ≤ H) (hη : 0<η) (hℓ : 0<(clock.ℓ:ℝ))
    (tick : (clock.ℓ:ℝ) < tickLimit H η hη)
    (small : (13+1/g)*(Δ:ℝ)^2*(2*(clock.ℓ:ℝ))+(62+η)*(clock.ℓ:ℝ) ≤
      min 1 ((4*Real.exp (-1))*g/(1+1/g))) (boxes : KMeansKernel.remaining) :
    let price := fun j f => dist (client j) (site f)^2
    let ℓ := (clock.ℓ:ℝ)
    let step := trackedStep geom clock threshold price (fun _ I => clockCoef t (oldMass g I)) T
    expect step (trackedValue (t+ℓ) g R (price j) j) ≤ trackedValue t g R (price j) j T+
      ℓ*(valueRate Δ g ζ η ℓ*V₀ + radiusRate Δ (clock.φ:ℝ) ℓ*R) := by
  let I := T.alive j
  let V := oldCost g (fun h : Copy F Δ => dist (client j) (site h.1)^2) I
  let ℓ := (clock.ℓ:ℝ)
  let t0 := trackedValue t g R (fun f => dist (client j) (site f)^2) j T
  have vn : 0≤V := Finset.sum_nonneg fun _ _ => mul_nonneg hg.le (sq_nonneg _)
  have pn : (0:ℝ)≤clock.p := by exact_mod_cast clock.nonnegative
  have nc : I.card*Δ ≤ Δ^2 := by simpa [pow_two] using Nat.mul_le_mul_right Δ card
  have ncR : ((I.card*Δ:ℕ):ℝ)≤(Δ:ℝ)^2 := by exact_mod_cast nc
  have pp := probability_le clock
  have unit : oldMass g I≤1 := (mul_le_mul_of_nonneg_left (by exact_mod_cast card : (I.card:ℝ) ≤ Δ) hg.le).trans_eq scale
  have step := tracked_step_estimate geom site metric clock threshold T client j g t R ζ η H hg scale ht r0 unit near
    hz zmax taper hor hη hℓ tick (le_trans (by gcongr) small) boxes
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

#print axioms step_uniform
end
end KMeansPhysicalCopies
