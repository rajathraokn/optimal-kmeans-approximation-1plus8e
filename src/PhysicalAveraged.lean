import PhysicalRealMoments
import PhysicalNormalization
import PhysicalClock
import PositiveRound
namespace KMeansPhysicalCopies
open KMeansHistory KMeansFCI KMeansPhysicalGenerator
open scoped BigOperators Classical
noncomputable section

theorem averaged_generator_view [SamplingOrder F] (state : State F J Δ) (geom : Geometry F) (clock : Clock Δ)
    (I : Finset (Copy F Δ)) (live : I ⊆ state.active) (price : F → ℝ) (g t b : ℝ) :
    let A := state.active
    let E := A \ I
    let M := graphLaw state geom clock
    let ed := fun n i h => edgeBit A (indexVal M n) i h
    let c := fun (i : Copy F Δ) => price i.1
    let V := oldCost g c I
    let y := oldMass g I
    let a := clockCoef t y
    let B := KMeansClock.B (xclock t)
    expect (asHistory M (graphOK state geom clock).1) (fun G => fullGenerator A I G price g (clockM t) B b) =
      integrate (indexWt M) (fun n => atGraph (fun _ : I => g) (fun i => c i.1)
        (fun _ : E => g) (fun h => min b (c h.1))
        (fun i h => ed n i.1 h.1) (fun i h => ed n i.1 h.1) a B V (a*V+(1-y)*b)) := by
  dsimp only
  rw [← index_expect]
  apply congrArg
  funext n
  simpa only [clock_formula,frozenValue,KMeansSquared.potential] using
    fullGenerator_eq state.active I (indexVal _ n) price g (clockM t) (KMeansClock.B (xclock t)) b live

/-- Equation (24) for the actual realized graph law when the client's surviving
squared cost is positive. The pointwise kernel remains an explicit input. -/
theorem physical_positive_generator [SamplingOrder F] [PseudoMetricSpace X] (geom : Geometry F) (site : F → X)
    (metric : ∀ i j, (geom.d i j:ℝ)=dist (site i) (site j)) (clock : Clock Δ)
    (state : State F J Δ) (I : Finset (Copy F Δ)) (live : I ⊆ state.active)
    (client : X) (g t b ζ : ℝ) (hg : 0<g) (scale : g*(Δ:ℝ)=1) (ht : 0≤t)
    (unit : oldMass g I≤1) (_hb : 0≤b) (hz : 0≤ζ) (zmax : ζ≤1/2)
    (taper : |(clock.τ:ℝ)-(21/25*KMeansClock.slope (xclock t))|≤ζ)
    (boxes : KMeansKernel.remaining)
    (vpos : 0<oldCost g (fun h : Copy F Δ => dist client (site h.1)^2) I) :
    let price := fun f => dist client (site f)^2
    let V := oldCost g (fun h : Copy F Δ => price h.1) I
    let B := KMeansClock.B (xclock t)
    let L := asHistory (graphLaw state geom clock) (graphOK state geom clock).1
    clockSlope t (oldMass g I)*V + expect L (fun G => fullGenerator state.active I G price g (clockM t) B b)
      ≤ B*g*V+153*ζ*V
 := by
  let A := state.active
  let E := A \ I
  let M := graphLaw state geom clock
  let x := xclock t
  let y := oldMass g I
  let B := KMeansClock.B x
  let distJ (i : Copy F Δ) := dist client (site i.1)
  let price (f : F) := dist client (site f)^2
  let c (i : Copy F Δ) := price i.1
  let V := oldCost g c I
  let σ := Real.sqrt (V/y)
  let π := fun _ : I => g/y
  let d := fun i : I => distJ i.1/σ
  let n := fun i : I => rawRadius A geom clock i.1/σ
  let q := realQ A geom clock
  let s := fun i : I => squareRatio E g (q i.1)
  let D := fun i j : I => dist (site i.1.1) (site j.1.1)/σ
  let ed := fun z i h => edgeBit A (indexVal M z) i h
  let hab := fun h : E => min b (c h.1)
  obtain ⟨y0,sp,form,πsum,normalized⟩ := normalized_data I g distJ hg vpos
  change 0<σ at sp
  change 0<y at y0
  change y*σ^2=V at form
  have x0 : 0<x := Real.exp_pos _
  have x1 : x≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have st (i : I) := node_stats state geom clock I live g hg.le scale i.1
  have prop (i j : I) := (real_node state geom clock i.1).2.2 j.1 (live j.2)
  have tri (i j : I) : D i j ≤ d i+d j := by
    have hh := dist_triangle (site i.1.1) client (site j.1.1)
    rw [dist_comm (site i.1.1) client] at hh
    dsimp only [D,d,distJ]; rw [← add_div]; exact div_le_div_of_nonneg_right hh sp.le
  have rule (i j : I) (sm : q i.1 j.1<1) : n i*(1-(clock.τ:ℝ)*q i.1 j.1) ≤ D i j := by
    have hh := (prop i j).2.1 sm
    rw [metric] at hh
    dsimp only [n,D]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hh sp.le
  have mass (i : I) : y*avg π (fun j : I => q i.1 j.1)=sumRow I g (q i.1) :=
    uniform_average I g y y0 _
  have back (a : ℝ) : σ*(a/σ)=a := by field_simp
  have piMass (i:I) : y*π i=g := by dsimp [π]; field_simp
  have cost (i:I) : (σ*d i)^2=c i.1 := by rw [show σ*d i=distJ i.1 from back _]
  have calcGen := KMeansPhysicalDrift.positive_round boxes (indexWt M) π d n s D
    (fun i j : I => q i.1 j.1) (fun (i:I) (h:E) => q i.1 h.1)
    (fun z i h => ed z i.1 h.1) (fun z i h => ed z i.1 h.1)
    (fun _ : E => g) hab x y σ (clock.τ:ℝ) ζ g b x0 x1 y0 unit sp
    (index_mass _ (graphOK state geom clock).1) (fun _ => div_nonneg hg.le y0.le) πsum
    (fun _ => div_nonneg dist_nonneg sp.le)
    (fun i => div_nonneg (real_node state geom clock i.1).1 sp.le) normalized
    (fun i => (st i).2.1) (fun i j => (prop i j).1)
    (by exact_mod_cast clock.taper.1.le)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr clock.taper.2)
    hz zmax taper (fun _ _ => div_nonneg dist_nonneg sp.le) tri rule
    (fun i j => real_edge_marginal state geom clock i.1 j.1 (live i.2) (live j.2))
    (fun i h => real_edge_marginal state geom clock i.1 h.1 (live i.2) (Finset.mem_sdiff.mp h.2).1)
    (fun _ => hg.le)
    (fun i => by rw [mass,integral_on E g (q i.1)]; exact (st i).2.2.1)
    (fun i => by rw [mass,integral_on E g (fun h => (q i.1 h)^2),mul_comm (s i)]; exact (st i).2.2.2)
    (fun i => by
      rw [mass,show σ*d i=distJ i.1 from back _,show σ*n i=rawRadius A geom clock i.1 from back _]
      exact metric_row_cap state geom clock I live g hg.le scale site metric client unit b i.1)
    (by
      dsimp only; simp_rw [piMass,cost,form]
      exact mixed_prices state geom clock I E live Finset.sdiff_subset g scale c (fun _ _ => sq_nonneg _))
  dsimp only at calcGen ⊢
  simp_rw [piMass,cost,form] at calcGen
  rw [averaged_generator_view state geom clock I live price g t b,clock_slope_eq]
  exact calcGen

#print axioms physical_positive_generator
end
end KMeansPhysicalCopies
