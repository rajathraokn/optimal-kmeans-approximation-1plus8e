import PivotGraph
import PivotTransition
import PhysicalHistories

namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding
open private KMeansPhysicalCopies.at_start from PhysicalHistories
variable {F : Type*} {Δ : ℕ} [DecidableEq F] [LinearOrder (Copy F Δ)]

variable [LinearOrder (Copy F Δ × Copy F Δ)] [LinearOrder (Action F Δ)]

private def selectedActions (A : Finset (Copy F Δ)) (G : Graph F Δ) (c : Clock Δ) :
    KMeansHistory.Law (Sample F Δ) :=
  let z := pivotBranches A G c.B c.p c.φ c.nonnegative c.boost.1 c.legal
  asHistory (mixBranches z.val.1 z.val.2) (mix_valid _ _ z.property.1 z.property.2.1)

/-- Actual joint enumeration of the realized graph and its conditional actions. -/
def roundSamplesWith (A : Finset (Copy F Δ)) (geom : Geometry F) (c : Clock Δ) (mass : Δ ≤ A.card)
    (threshold : Graph F Δ → ℚ) :
    KMeansHistory.Law (Graph F Δ × Sample F Δ) :=
  let graphs := pivotGraph A geom c mass
  KMeansHistory.bind (asHistory graphs.val graphs.property.2.1) fun G =>
    KMeansHistory.bind (selectedActions A G {c with B := threshold G}) fun w => KMeansHistory.start (G,w)

theorem roundSamplesWith_survival (A : Finset (Copy F Δ)) (geom : Geometry F) (c : Clock Δ) (mass : Δ ≤ A.card)
    (threshold : Graph F Δ → ℚ) (orig : Finset (Copy F Δ)) (sub : orig ⊆ A) (i : Copy F Δ) (hi : i ∈ orig) :
    KMeansHistory.expect (roundSamplesWith A geom c mass threshold)
      (fun z => (flag (i ∈ remain A orig z.1 (threshold z.1) z.2) : ℝ)) ≤ ((1-c.ℓ/2 : ℚ):ℝ) := by
  let graphs := pivotGraph A geom c mass
  let L := asHistory graphs.val graphs.property.2.1
  unfold roundSamplesWith
  rw [KMeansHistory.tower, ← KMeansHistory.exp_const L (((1-c.ℓ/2):ℚ):ℝ)]
  apply KMeansHistory.exp_mono
  intro a ha
  rw [KMeansHistory.tower]
  simp only [KMeansPhysicalCopies.at_start]
  let z := pivotBranches A a.2 (threshold a.2) c.p c.φ c.nonnegative c.boost.1 c.legal
  let f := fun w => flag (i ∈ remain A orig a.2 (threshold a.2) w)
  change KMeansHistory.expect (asHistory (mixBranches z.val.1 z.val.2) (mix_valid _ _ z.property.1 z.property.2.1)) (fun w => (f w : ℝ)) ≤ _
  rw [cast_mean]
  have ok := ((pivotGraph_spec A geom c mass).2.2.1 a ha).2.1
  exact_mod_cast pivot_survival A a.2 (threshold a.2) c.p c.φ c.ℓ c.positive c.nonnegative c.boost.1 c.boost.2
    c.legal c.rate c.tick c.small (fun j hj => (ok j hj).1) orig sub i hi

def roundSamples (A : Finset (Copy F Δ)) (geom : Geometry F) (c : Clock Δ) (mass : Δ ≤ A.card) :
    KMeansHistory.Law (Graph F Δ × Sample F Δ) :=
  roundSamplesWith A geom c mass (fun _ => c.B)

theorem roundSamples_survival (A : Finset (Copy F Δ)) (geom : Geometry F) (c : Clock Δ) (mass : Δ ≤ A.card)
    (orig : Finset (Copy F Δ)) (sub : orig ⊆ A) (i : Copy F Δ) (hi : i ∈ orig) :
    KMeansHistory.expect (roundSamples A geom c mass)
      (fun z => (flag (i ∈ remain A orig z.1 c.B z.2) : ℝ)) ≤ ((1-c.ℓ/2 : ℚ):ℝ) := by
  exact roundSamplesWith_survival A geom c mass (fun _ => c.B) orig sub i hi

#print axioms roundSamples
#print axioms roundSamples_survival
end KMeansPhysicalCopies
