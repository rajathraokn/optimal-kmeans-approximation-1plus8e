import PhysicalAdaptive
import PhysicalForced

/-! The common finite history law on physical states and their client
analysis sets. The transition projects to the unmarked algorithm: no
choice made from a real-valued potential enters a graph or action law. -/
namespace KMeansPhysicalCopies
open scoped BigOperators Classical
noncomputable section
universe u v
variable {F : Type u} {C : Type v} {Δ : ℕ}

structure Tracked (F : Type u) (C : Type v) (Δ : ℕ) where
  phys : State F C Δ
  alive : C → Finset (Copy F Δ)
  within : ∀ j, alive j ⊆ phys.old j

def initialTracked (S : State F C Δ) : Tracked F C Δ := ⟨S,S.old,fun _ => Finset.Subset.rfl⟩

theorem remain_mono (A I J : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (sub : I ⊆ J) : remain A I G B w ⊆ remain A J G B w := by
  intro i hi
  obtain ⟨⟨old,er⟩,rst⟩ := (mem_old ..).mp hi
  exact (mem_old ..).mpr ⟨⟨sub old,er⟩,rst⟩

theorem batch_lineage (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (price : F → ℝ) (a : ℝ) : batchShadow A S G B w price a ⊆ remain A S G B w :=
  (shadow_sub_remain A _ G B w price a).trans (remain_mono A _ S G B w Finset.sdiff_subset)

/-- Filtering an analysis-only identity requires a physical loss of an
identity that was present in the client's pre-round physical lineage. -/
theorem batch_guard (A S O : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (price : F → ℝ) (a : ℝ) (sub : S ⊆ O) (kept : remain A O G B w=O) :
    batchShadow A S G B w price a = S := by
  have stay (i) (hi : i ∈ S) : i ∈ remain A O G B w := by rw [kept]; exact sub hi
  have clear (i) (hi : i ∈ S) : i.1 ∉ forcedSites A G B := by
    intro force
    apply ((mem_old ..).mp (stay i hi)).2
    rw [reset_by_chosen]
    exact Finset.mem_union_left _ force
  rw [batch_clear _ _ _ _ _ _ _ clear]
  apply shadow_guard
  ext i
  constructor
  · intro hm; exact ((mem_old ..).mp hm).1.1
  · intro hi
    have old := (mem_old ..).mp (stay i hi)
    exact (mem_old ..).mpr ⟨⟨hi,old.1.2⟩,old.2⟩

def trackAdvance (T : Tracked F C Δ) (G : Graph F Δ) (ok : admissible T.phys.active G)
    (B : ℚ) (w : Sample F Δ) (price : C → F → ℝ) (coef : C → Finset (Copy F Δ) → ℝ) :
    Tracked F C Δ where
  phys := advance T.phys G ok B w
  alive := fun j => batchShadow T.phys.active (T.alive j) G B w (price j) (coef j (T.alive j))
  within := fun j => (batch_lineage ..).trans (remain_mono _ _ _ _ _ _ (T.within j))

def trackBranch [SamplingOrder F] (T : Tracked F C Δ) (G : Graph F Δ) (clock : Clock Δ)
    (price : C → F → ℝ) (coef : C → Finset (Copy F Δ) → ℝ) :=
  if h : admissible T.phys.active G then
    KMeansHistory.bind (actionLaw T.phys.active G clock h)
      (fun w => KMeansHistory.start (trackAdvance T G h clock.B w price coef))
  else KMeansHistory.start T

def trackedStep [SamplingOrder F] (geom : Geometry F) (clock : Clock Δ) (threshold : State F C Δ → Graph F Δ → ℚ)
    (price : C → F → ℝ) (coef : C → Finset (Copy F Δ) → ℝ) (T : Tracked F C Δ) :=
  KMeansHistory.bind (asHistory (graphLaw T.phys geom clock) (graphOK T.phys geom clock).1)
    (fun G => trackBranch T G (clock.withThreshold (threshold T.phys G)) price coef)

#print axioms batch_guard
end
end KMeansPhysicalCopies
