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

end
end KMeansPhysicalCopies
