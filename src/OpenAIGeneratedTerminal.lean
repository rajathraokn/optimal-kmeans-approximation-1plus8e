import OpenAITrackedDrift
import PreparedRestriction
namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansRounding KMeansCompletion
open OAI.MetricKMedian.RationalPhysicalKernel (enumeration copyOrder)
open scoped Classical
noncomputable section
variable {m Δ : ℕ} {J : Type}
local instance : LinearOrder (Copy (Fin m) Δ) := copyOrder
theorem backup_distance [PseudoMetricSpace X] (geom : Geometry (Fin m)) (site : (Fin m) → X)
    (metric : ∀ i j, (geom.d i j:ℝ) = dist (site i) (site j)) (clock : Clock Δ)
    (s : State (Fin m) J Δ) (a) (ha : a ∈ (graphDistribution s geom clock).atoms) (N : Finset (Copy (Fin m) Δ))
    (sub : N ⊆ s.active) (size : N.card=Δ) (j : X) (R : ℝ)
    (near : ∀ t ∈ N, dist j (site t.1) ≤ R) (i : Copy (Fin m) Δ) (hi : i ∈ N)
    (h : Copy (Fin m) Δ) (edge : h ∈ inbound s.active a.2 i) : dist j (site h.1) ≤ 5*R := by
  have data := real_node s geom clock i
  have live := (in_inbound ..).mp edge
  have src := ((openAIGraphLaw_spec s.active geom clock s.mass (enumeration s.active)).2.2.1 a ha).2.2 i (sub hi) h edge
  have node : (pivotNode s.active geom clock i).2 h = (nodeData s.active geom clock.τ i).2 h :=
    congrArg (fun o : LinearOrder (Copy (Fin m) Δ) =>
      (@clippedNode (Fin m) Δ inferInstance o s.active geom clock.τ i).2 h) (GraphFromState.order_eq m Δ)
  have pos := src.trans_eq node
  apply first_removal_backup s.active N Δ (fun t => site t.1) j i h R (rawRadius s.active geom clock i)
    (clock.τ:ℝ) (realQ s.active geom clock i) sub size hi live.1 (by unfold realQ; exact_mod_cast pos) near
    (fun f hf => (data.2.2 f hf).1) data.2.1 data.1 (by exact_mod_cast clock.taper.1.le)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr clock.taper.2)
  intro f hf
  simpa only [metric] using (data.2.2 f hf).2
theorem keeps_backup [PseudoMetricSpace X] (geom : Geometry (Fin m)) (site : (Fin m) → X)
    (metric : ∀ i j, (geom.d i j:ℝ) = dist (site i) (site j)) (clock : Clock Δ)
    (T : Tracked (Fin m) J Δ) (a) (ha : a ∈ (graphDistribution T.phys geom clock).atoms) (B : ℚ)
    (w : Sample (Fin m) Δ) (price : J → (Fin m) → ℝ) (coef : J → Finset (Copy (Fin m) Δ) → ℝ)
    (N : Finset (Copy (Fin m) Δ)) (size : N.card=Δ) (j : J) (client : X) (R : ℝ)
    (near : ∀ t ∈ N, dist client (site t.1) ≤ R) (inv : hasBackup N j client site R T) :
    hasBackup N j client site R (trackAdvance T a.2 (admissible_atom T.phys geom clock a ha) B w price coef) := by
  let A := T.phys.active
  let G := a.2
  have ok := admissible_atom T.phys geom clock a ha
  change (_ ∧ _) ∨ ∃ f ∈ fullSites (update A G B w), dist client (site f) ≤ 5*R
  rcases inv with ⟨phys,alive⟩ | ⟨f,full,close⟩
  · have sub : N ⊆ A := phys ▸ T.phys.lineage j
    by_cases keep : remain A N G B w = N
    · left
      constructor
      · change remain A (T.phys.old j) G B w=N
        rwa [phys]
      · change batchShadow A (T.alive j) G B w (price j) (coef j (T.alive j))=N
        rw [alive]
        exact batch_guard A N N G B w _ _ Finset.Subset.rfl keep
    · right
      have removed : ∃ i ∈ N, i ∉ remain A N G B w := by
        by_contra! h
        apply keep
        exact Finset.Subset.antisymm (fun t ht => ((mem_old ..).mp ht).1.1) h
      obtain ⟨i,hi,lost⟩ := removed
      have full f (hf : f ∈ resetAt A G B w) :=
        (mem_fullSites (update A G B w) f clock.positive).mpr (reset_makes_full A G B w f hf)
      rcases removed_cause A N G B w i hi lost with er | reset
      · obtain ⟨h,edge,openH⟩ := erasure_opens_source A G B w i er
        exact ⟨h.1,full _ openH,backup_distance geom site metric clock T.phys a ha N sub size client R near i hi h edge⟩
      · exact ⟨i.1,full _ reset,intact_radius _ _ _ (near i hi)⟩
  · right
    have stays := (transition_valid A ∅ G B w T.phys.mass (Finset.empty_subset _) ok).2.2
    exact ⟨f,(mem_fullSites _ _ clock.positive).mpr (stays f ((mem_fullSites _ _ clock.positive).mp full)),close⟩
theorem history_invariant [PseudoMetricSpace X] (geom : Geometry (Fin m)) (site : (Fin m) → X)
    (metric : ∀ i j, (geom.d i j:ℝ) = dist (site i) (site j)) (clock : ℕ → Clock Δ)
    (threshold : ℕ → State (Fin m) J Δ → Graph (Fin m) Δ → ℚ) (initial : State (Fin m) J Δ)
    (price : J → (Fin m) → ℝ) (coef : ℕ → J → Finset (Copy (Fin m) Δ) → ℝ)
    (j : J) (client : X) (R : ℝ) (size : (initial.old j).card=Δ)
    (near : ∀ t ∈ initial.old j, dist client (site t.1) ≤ R) (n : ℕ) :
    let N := initial.old j
    let step := fun r => tracked geom (clock r) (threshold r) price (coef r)
    ∀ u ∈ (run (initialTracked initial) step n).atoms,
      u.2.phys.old j ⊆ N ∧ hasBackup N j client site R u.2 := by
  let P := fun u : Tracked (Fin m) J Δ =>
    u.phys.old j ⊆ initial.old j ∧ hasBackup (initial.old j) j client site R u
  refine run_atoms (initialTracked initial) _ P ⟨Finset.Subset.rfl,Or.inl ⟨rfl,rfl⟩⟩ ?_ n
  intro r T h
  refine bind_atoms _ _ P ?_
  intro a ha
  have ok := admissible_atom T.phys geom (clock r) a ha
  rw [trackedBranch,dite_eq_left ok]
  refine bind_atoms _ _ P ?_
  intro x _
  refine start_atoms _ P ?_
  refine ⟨?_,keeps_backup geom site metric (clock r) T a ha _ x.2 price (coef r)
    _ size j client R near h.2⟩
  intro i hi
  exact h.1 (((mem_old ..).mp hi).1.1)
def plan [LinearOrder J] [DecidableEq X] (geom : Geometry (Fin m)) (site : (Fin m) → X)
    (clock : ℕ → Clock Δ) (b : ℚ) (T : ℕ) (s : State (Fin m) J Δ)
    (C : Finset J) (R : J → ℚ) (fallback : (Fin m)) (price : J → (Fin m) → ℝ)
    (coef : ℕ → J → Finset (Copy (Fin m) Δ) → ℝ) : Plan X (Tracked (Fin m) J Δ) where
  startState := initialTracked s
  step := fun r => tracked geom (clock r) (fun u G => heavyThreshold b u.active G) price (coef r)
  rounds := T
  centers := fun u => (physicalCenters C s.old R fallback u.phys).image site
theorem terminal_bound [LinearOrder J] [PseudoMetricSpace X] [DecidableEq X]
    (geom : Geometry (Fin m)) (site : (Fin m) → X) (metricF : ∀ i j, (geom.d i j:ℝ)=dist (site i) (site j))
    (clock : ℕ → Clock Δ) (b : ℚ) (T : ℕ) (s : State (Fin m) J Δ)
    (C : Finset J) (R : J → ℚ) (fallback : (Fin m)) (client : J → X)
    (coef : ℕ → J → Finset (Copy (Fin m) Δ) → ℝ) (d : X → X → ℚ)
    (metric : ∀ i j, (d i j:ℝ)=dist i j) (dp : 0<Δ)
    (size : ∀ j ∈ C, (s.old j).card=Δ)
    (near : ∀ j ∈ C, ∀ h ∈ s.old j, dist (client j) (site h.1)≤(R j:ℝ))
    (j : J) (hj : j ∈ C) (t R' : ℝ) (ht : 0≤t) (r0 : 0≤R j) (rr : (R j:ℝ)≤R') :
    let price := fun j f => dist (client j) (site f)^2
    let P := GeneratedHistory.plan geom site clock b T s C R fallback price coef
    let g := 1/(Δ:ℝ)
    ∀ x ∈ P.finalLaw.atoms,
      let I := x.2.alive j
      let cap := physicalCap x.2.phys.active (25*R'^2) (price j)
      (clientCost d (client j) (P.centers x.2):ℝ) ≤
        clockValue t g cap (fun h => price j h.1) I+25*R'^2*oldMass g I := by
  let price := fun j f => dist (client j) (site f)^2
  let threshold := fun (_:ℕ) (u : State (Fin m) J Δ) G => heavyThreshold b u.active G
  dsimp only
  intro x hx
  obtain ⟨sub,backup⟩ := history_invariant geom site metricF clock threshold s price coef j
    (client j) (R j) (size j hj) (near j hj) T x hx
  let I := x.2.alive j
  let y := oldMass (1/(Δ:ℝ)) I
  have y0 : 0≤y := mul_nonneg (by positivity) (Nat.cast_nonneg I.card)
  have ranges := clock_ranges t ht
  have beta : 0 ≤ KMeansClock.B (xclock t) := le_trans (by positivity) ranges.2.2.1
  have pos : 0≤clockCoef t y := by
    rw [clock_formula]
    linarith only [ranges.1,mul_nonneg beta y0]
  exact terminal_cost C s.old R fallback x.2 dp size site client d metric near j hj
    (clockCoef t y) R' pos r0 rr sub backup

#print axioms terminal_bound
end
end KMeansPhysicalCopies.GeneratedHistory
