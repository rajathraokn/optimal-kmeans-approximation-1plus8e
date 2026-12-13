import PhysicalAveraged

namespace KMeansPhysicalCopies
open KMeansHistory KMeansFCI KMeansPhysicalGenerator
open scoped BigOperators Classical
noncomputable section

/-- Apply the zero-cost comparison to the same compressed graph as the
positive case, including an empty set of surviving client identities. -/
theorem physical_zero_generator [SamplingOrder F] [PseudoMetricSpace X] (geom : Geometry F) (site : F → X)
    (metric : ∀ i j, (geom.d i j:ℝ)=dist (site i) (site j)) (clock : Clock Δ)
    (state : State F J Δ) (I : Finset (Copy F Δ)) (live : I ⊆ state.active)
    (client : X) (g t b : ℝ) (hg : 0<g) (scale : g*(Δ:ℝ)=1) (unit : oldMass g I≤1)
    (zero : oldCost g (fun h : Copy F Δ => dist client (site h.1)^2) I=0) :
    let M := graphLaw state geom clock
    expect (asHistory M (graphOK state geom clock).1)
      (fun G => fullGenerator state.active I G (fun f => dist client (site f)^2) g
        (clockM t) (KMeansClock.B (xclock t)) b) ≤ 0 := by
  let A := state.active
  let E := A \ I
  let y := oldMass g I
  let M := graphLaw state geom clock
  let q := realQ A geom clock
  let ed := fun n i h => edgeBit A (indexVal M n) i h
  let s := fun i : I => squareRatio E g (q i.1)
  let price := fun f => dist client (site f)^2
  have vanish (i:I) : dist client (site i.1.1)=0 := by
    have low := Finset.single_le_sum (s:=I) (f:=fun h : Copy F Δ => g*dist client (site h.1)^2)
      (fun h _ => mul_nonneg hg.le (sq_nonneg _)) i.2
    change g*dist client (site i.1.1)^2 ≤ oldCost g (fun h : Copy F Δ => dist client (site h.1)^2) I at low
    rw [zero] at low
    have p : dist client (site i.1.1)^2 ≤ 0 := nonpos_of_mul_nonpos_right low hg
    nlinarith only [p,sq_nonneg (dist client (site i.1.1))]
  have zcost (i:I) : price i.1.1=0 := by simp [price,vanish i]
  have coloc (i j:I) : dist (site i.1.1) (site j.1.1) ≤ 0 := by
    have h := dist_triangle (site i.1.1) client (site j.1.1)
    rwa [dist_comm (site i.1.1) client,vanish i,vanish j,add_zero] at h
  have st (i:I) := node_stats state geom clock I live g hg.le scale i.1
  have bnd (i j:I) := (real_node state geom clock i.1).2.2 j.1 (live j.2)
  have summ : (∑ _i : I, g)=y := by simp [y,oldMass,mul_comm]
  have v := KMeansPhysicalDrift.zero_round (indexWt M) (fun _ : I => g) (fun i:I => rawRadius A geom clock i.1) s
    (fun i j:I => q i.1 j.1) (fun (i:I) (h:E) => q i.1 h.1)
    (fun n i j => ed n i.1 j.1) (fun n i h => ed n i.1 h.1)
    (fun _ : E => g) (fun h => min b (price h.1.1))
    (xclock t) y (clock.τ:ℝ) b (Real.exp_pos _)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr clock.taper.2)
    (index_mass _ (graphOK state geom clock).1) (fun _ => hg.le) summ
    (fun i => (real_node state geom clock i.1).1) (fun i j => (bnd i j).1)
    (fun i j small => by
      have hh := (bnd i j).2.1 small
      rw [metric] at hh
      exact hh.trans (coloc i j))
    (fun i j => real_edge_marginal state geom clock i.1 j.1 (live i.2) (live j.2))
    (fun i h => real_edge_marginal state geom clock i.1 h.1 (live i.2) (Finset.mem_sdiff.mp h.2).1)
    (fun i => by rw [integral_on E g (q i.1),integral_on I g (q i.1)]; exact (st i).2.2.1)
    (fun i => by
      rw [integral_on I g (q i.1)]
      have h := metric_row_cap state geom clock I live g hg.le scale site metric client unit b i.1
      simp only [vanish i] at h
      exact h)
  dsimp only
  rw [averaged_generator_view state geom clock I live price g t b]
  dsimp only
  change oldCost g (fun i : Copy F Δ => price i.1) I=0 at zero
  simp only [zero,zcost,mul_zero,zero_add]
  exact v

#print axioms physical_zero_generator
end
end KMeansPhysicalCopies
