import PhysicalRows
import PhysicalCenters
import RemovalFacts

namespace KMeansPhysicalCopies
open KMeansHistory KMeansCompletion
open scoped Classical
noncomputable section

theorem actual_backup [SamplingOrder F] [PseudoMetricSpace X] (geom : Geometry F) (site : F → X)
    (metric : ∀ i j, (geom.d i j:ℝ) = dist (site i) (site j)) (clock : Clock Δ)
    (s : State F J Δ) (a) (ha : a ∈ graphLaw s geom clock) (N : Finset (Copy F Δ))
    (sub : N ⊆ s.active) (size : N.card=Δ) (j : X) (R : ℝ)
    (near : ∀ t ∈ N, dist j (site t.1) ≤ R) (i : Copy F Δ) (hi : i ∈ N)
    (h : Copy F Δ) (edge : h ∈ inbound s.active a.2 i) : dist j (site h.1) ≤ 5*R := by
  have data := real_node s geom clock i
  have live := (in_inbound ..).mp edge
  have pos := supported_edge s geom clock a ha i (sub hi) h edge
  apply first_removal_backup s.active N Δ (fun t => site t.1) j i h R (rawRadius s.active geom clock i)
    (clock.τ:ℝ) (realQ s.active geom clock i) sub size hi live.1 (by unfold realQ; exact_mod_cast pos) near
    (fun f hf => (data.2.2 f hf).1) data.2.1 data.1 (by exact_mod_cast clock.taper.1.le)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr clock.taper.2)
  intro f hf
  simpa only [metric] using (data.2.2 f hf).2

def hasBackup [PseudoMetricSpace X] (N : Finset (Copy F Δ)) (j : J) (client : X)
    (site : F → X) (R : ℝ) (T : Tracked F J Δ) : Prop :=
  (T.phys.old j = N ∧ T.alive j=N) ∨ ∃ f ∈ fullSites T.phys.active, dist client (site f) ≤ 5*R

theorem backup_round [SamplingOrder F] [PseudoMetricSpace X] (geom : Geometry F) (site : F → X)
    (metric : ∀ i j, (geom.d i j:ℝ) = dist (site i) (site j)) (clock : Clock Δ)
    (T : Tracked F J Δ) (a) (ha : a ∈ graphLaw T.phys geom clock) (B : ℚ)
    (w : Sample F Δ) (price : J → F → ℝ) (coef : J → Finset (Copy F Δ) → ℝ)
    (N : Finset (Copy F Δ)) (size : N.card=Δ) (j : J) (client : X) (R : ℝ)
    (near : ∀ t ∈ N, dist client (site t.1) ≤ R) (inv : hasBackup N j client site R T) :
    hasBackup N j client site R (trackAdvance T a.2 ((graphOK T.phys geom clock).2 a ha) B w price coef) := by
  let A := T.phys.active
  let G := a.2
  have ok := (graphOK T.phys geom clock).2 a ha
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
        exact ⟨h.1,full _ openH,actual_backup geom site metric clock T.phys a ha N sub size client R near i hi h edge⟩
      · exact ⟨i.1,full _ reset,intact_radius _ _ _ (near i hi)⟩
  · right
    have stays := (transition_valid A ∅ G B w T.phys.mass (Finset.empty_subset _) ok).2.2
    exact ⟨f,(mem_fullSites _ _ clock.positive).mpr (stays f ((mem_fullSites _ _ clock.positive).mp full)),close⟩

#print axioms backup_round
end
end KMeansPhysicalCopies
