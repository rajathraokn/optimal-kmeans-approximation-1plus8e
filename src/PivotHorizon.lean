import PivotUpdates
open KMeansHistory hiding Law
namespace KMeansPhysicalCopies
open KMeansRounding
open private KMeansPhysicalCopies.at_start from PhysicalHistories
open private KMeansPhysicalCopies.selectedActions from PivotPhysical
variable {F C : Type*} {Δ : ℕ} [DecidableEq F] [LinearOrder (Copy F Δ)]
  [LinearOrder (Copy F Δ × Copy F Δ)] [LinearOrder (Action F Δ)]

private theorem sampled_graph (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ)
    (mass : Δ ≤ A.card) (threshold : Graph F Δ → ℚ) (v) (hv : v ∈ (roundSamplesWith A geom clock mass threshold).atoms) :
    admissible A v.2.1 := by
  obtain ⟨parent,hp,rest⟩ := List.mem_flatMap.mp hv
  obtain ⟨child,hc,eq⟩ := List.mem_map.mp rest
  obtain ⟨raw,_,tail⟩ := List.mem_flatMap.mp hc
  obtain ⟨endpt,he,eq'⟩ := List.mem_map.mp tail
  have terminal : endpt = (1,(parent.2,raw.2)) := List.mem_singleton.mp he
  subst v
  subst child
  subst endpt
  exact ((pivotGraph_spec A geom clock mass).2.2.1 parent hp).2.1

omit [LinearOrder (Copy F Δ × Copy F Δ)] [LinearOrder (Action F Δ)] in
/-- The fallback makes this routine total on arbitrary actions and graphs. -/
def applyDraw (S : State F C Δ) (B : ℚ) (z : Graph F Δ × Sample F Δ) : State F C Δ :=
  let e := effects S.active z.1 B z.2
  let V := refill S.active e.1 e.2
  if hv : Δ ≤ V.card then
    ⟨V,fun c => keep (S.old c) e.1 e.2,hv,fun c => by
      dsimp only [V]
      rw [keep_eq,refill_eq]
      exact old_in_next _ _ _ _ (S.lineage c)⟩
  else S

omit [LinearOrder (Copy F Δ × Copy F Δ)] [LinearOrder (Action F Δ)] in
theorem applyDraw_old (S : State F C Δ) (B : ℚ) (z : Graph F Δ × Sample F Δ)
    (good : admissible S.active z.1) (c : C) :
    (applyDraw S B z).old c = remain S.active (S.old c) z.1 B z.2 := by
  have cap := (transition_valid S.active (S.old c) z.1 B z.2 S.mass (S.lineage c) good).1
  unfold update at cap
  simp only [applyDraw,effects_eq,refill_eq,keep_eq,dite_eq_left cap,remain]

/-- Executable transition on live copies and each client's original identities. -/
def pivotStepWith (geom : Geometry F) (clock : Clock Δ) (threshold : State F C Δ → Graph F Δ → ℚ) (S : State F C Δ) :=
  bind (roundSamplesWith S.active geom clock S.mass (threshold S)) fun z => start (applyDraw S (threshold S z.1) z)

theorem pivotStepWith_old (geom : Geometry F) (clock : Clock Δ) (threshold : State F C Δ → Graph F Δ → ℚ) (S : State F C Δ) (c : C) (i : Copy F Δ) :
    expect (pivotStepWith geom clock threshold S) (fun s => (flag (i ∈ s.old c) : ℝ)) ≤
      (1-(clock.ℓ:ℝ)/2)*(flag (i ∈ S.old c):ℝ) := by
  let L := roundSamplesWith S.active geom clock S.mass (threshold S)
  unfold pivotStepWith
  rw [tower]
  simp only [KMeansPhysicalCopies.at_start]
  have rewrite_kept := exp_mono L (fun z => (flag (i ∈ (applyDraw S (threshold S z.1) z).old c):ℝ))
    (fun z => (flag (i ∈ remain S.active (S.old c) z.1 (threshold S z.1) z.2):ℝ))
    (fun a ha => by rw [applyDraw_old S (threshold S a.2.1) _ (sampled_graph _ _ _ _ (threshold S) a ha) c])
  apply rewrite_kept.trans
  by_cases hi : i ∈ S.old c
  · have bound := roundSamplesWith_survival S.active geom clock S.mass (threshold S) (S.old c) (S.lineage c) i hi
    simpa [L,flag,hi] using bound
  · have zero := exp_mono L (fun z => (flag (i ∈ remain S.active (S.old c) z.1 (threshold S z.1) z.2):ℝ))
        (fun _ => 0) (by
          intro a _
          have miss : i ∉ remain S.active (S.old c) a.2.1 (threshold S a.2.1) a.2.2 := fun h =>
            hi ((mem_old ..).mp h).1.1
          simp [flag,miss])
    simpa [flag,hi,exp_const] using zero

theorem pivotHorizonWith (geom : Geometry F) (clocks : ℕ → Clock Δ) (threshold : ℕ → State F C Δ → Graph F Δ → ℚ) (S : State F C Δ) (c : C) (i : Copy F Δ)
    (ℓ : ℚ) (fixed : ∀ r, (clocks r).ℓ=ℓ) (upper : ℓ≤2) (T : ℕ) :
    expect (run S (fun r => pivotStepWith geom (clocks r) (threshold r)) T) (fun s => (flag (i ∈ s.old c):ℝ)) ≤
      (1-(ℓ:ℝ)/2)^T*(flag (i ∈ S.old c):ℝ) := by
  have sign : 0 ≤ 1-(ℓ:ℝ)/2 := by
    have le : (ℓ:ℝ) ≤ 2 := by exact_mod_cast upper
    linarith
  induction T with
  | zero => simp [run,KMeansPhysicalCopies.at_start]
  | succ r ih =>
    rw [run,tower]
    let L := run S (fun t => pivotStepWith geom (clocks t) (threshold t)) r
    have mono := exp_mono L
      (fun s => expect (pivotStepWith geom (clocks r) (threshold r) s) (fun t => (flag (i ∈ t.old c):ℝ)))
      (fun s => (1-(ℓ:ℝ)/2)*(flag (i ∈ s.old c):ℝ))
      (fun a _ => by simpa only [fixed r] using pivotStepWith_old geom (clocks r) (threshold r) a.2 c i)
    rw [exp_mul] at mono
    have scaled := mul_le_mul_of_nonneg_left ih sign
    rw [pow_succ]
    exact mono.trans (by nlinarith only [scaled])

def pivotStep (geom : Geometry F) (clock : Clock Δ) (S : State F C Δ) :=
  pivotStepWith geom clock (fun _ _ => clock.B) S

theorem pivotStep_old (geom : Geometry F) (clock : Clock Δ) (S : State F C Δ) (c : C) (i : Copy F Δ) :
    expect (pivotStep geom clock S) (fun s => (flag (i ∈ s.old c) : ℝ)) ≤
      (1-(clock.ℓ:ℝ)/2)*(flag (i ∈ S.old c):ℝ) := by
  exact pivotStepWith_old geom clock (fun _ _ => clock.B) S c i

theorem pivotHorizon (geom : Geometry F) (clocks : ℕ → Clock Δ) (S : State F C Δ) (c : C) (i : Copy F Δ)
    (ℓ : ℚ) (fixed : ∀ r, (clocks r).ℓ=ℓ) (upper : ℓ≤2) (T : ℕ) :
    expect (run S (fun r => pivotStep geom (clocks r)) T) (fun s => (flag (i ∈ s.old c):ℝ)) ≤
      (1-(ℓ:ℝ)/2)^T*(flag (i ∈ S.old c):ℝ) := by
  exact pivotHorizonWith geom clocks (fun r _ _ => (clocks r).B) S c i ℓ fixed upper T

#print axioms pivotHorizon
end KMeansPhysicalCopies
