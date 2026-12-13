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

private theorem start_expect {T : Type*} (s : T) (f : T → ℝ) :
    KMeansHistory.expect (KMeansHistory.start s) f = f s := by
  simp [KMeansHistory.expect,KMeansHistory.expList,KMeansHistory.start]

theorem tracked_projects [SamplingOrder F] (geom : Geometry F) (clock : Clock Δ) (threshold : State F C Δ → Graph F Δ → ℚ)
    (price : C → F → ℝ) (coef : C → Finset (Copy F Δ) → ℝ) (T : Tracked F C Δ) (f : State F C Δ → ℝ) :
    KMeansHistory.expect (trackedStep geom clock threshold price coef T) (fun u => f u.phys) =
      KMeansHistory.expect (adaptiveStep geom clock threshold T.phys) f := by
  rw [trackedStep,adaptiveStep,KMeansHistory.tower,KMeansHistory.tower]
  apply congrArg
  funext G
  by_cases ok : admissible T.phys.active G
  · simp only [trackBranch,branchStep,ok,dif_pos,KMeansHistory.tower,start_expect]
    rfl
  · rw [trackBranch,branchStep,dif_neg ok,dif_neg ok,start_expect,start_expect]

theorem tracked_projects_run [SamplingOrder F] (geom : Geometry F) (clocks : ℕ → Clock Δ)
    (threshold : ℕ → State F C Δ → Graph F Δ → ℚ)
    (price : C → F → ℝ) (coef : ℕ → C → Finset (Copy F Δ) → ℝ) (T : Tracked F C Δ)
    (n : ℕ) (f : State F C Δ → ℝ) :
    KMeansHistory.expect (KMeansHistory.run T (fun r => trackedStep geom (clocks r) (threshold r) price (coef r)) n)
      (fun u => f u.phys) = KMeansHistory.expect (KMeansHistory.run T.phys
        (fun r => adaptiveStep geom (clocks r) (threshold r)) n) f := by
  induction n generalizing f with
  | zero => simp [KMeansHistory.run,start_expect]
  | succ r ih =>
    rw [KMeansHistory.run,KMeansHistory.run,KMeansHistory.tower,KMeansHistory.tower]
    simp_rw [tracked_projects]
    exact ih (fun s => KMeansHistory.expect (adaptiveStep geom (clocks r) (threshold r) s) f)

/-- The survivor inequality used at the endpoint applies also to the
smaller, marked identity set defining the actual potential. -/
theorem tracked_survival [SamplingOrder F] (geom : Geometry F) (clock : Clock Δ) (threshold : State F C Δ → Graph F Δ → ℚ)
    (price : C → F → ℝ) (coef : C → Finset (Copy F Δ) → ℝ) (T : Tracked F C Δ) (j : C) :
    KMeansHistory.expect (trackedStep geom clock threshold price coef T) (fun u => ((u.alive j).card:ℝ)) ≤
      (1-(clock.ℓ:ℝ)/2)*((T.alive j).card:ℝ) := by
  rw [trackedStep,KMeansHistory.tower]
  let L := asHistory (graphLaw T.phys geom clock) (graphOK T.phys geom clock).1
  apply (KMeansHistory.exp_mono L _ (fun _ => (1-(clock.ℓ:ℝ)/2)*((T.alive j).card:ℝ)) ?_).trans_eq (KMeansHistory.exp_const ..)
  intro x hx
  let G := x.2
  have ok := (graphOK T.phys geom clock).2 x hx
  let ac := clock.withThreshold (threshold T.phys G)
  let original : State F C Δ := ⟨T.phys.active,T.alive,T.phys.mass,fun c => (T.within c).trans (T.phys.lineage c)⟩
  rw [trackBranch,dif_pos ok,KMeansHistory.tower]
  simp_rw [start_expect]
  apply (KMeansHistory.exp_mono (actionLaw T.phys.active G ac ok) _
    (fun w => ((advance original G ok ac.B w).old j).card) ?_).trans (action_survives original G ac ok j)
  intro s _
  change ((batchShadow T.phys.active (T.alive j) G ac.B s.2 (price j) (coef j (T.alive j))).card:ℝ) ≤
    ((remain T.phys.active (T.alive j) G ac.B s.2).card:ℝ)
  exact_mod_cast Finset.card_le_card (batch_lineage T.phys.active (T.alive j) G ac.B s.2 (price j) (coef j (T.alive j)))

#print axioms tracked_projects_run
#print axioms batch_guard
#print axioms tracked_survival
end
end KMeansPhysicalCopies
