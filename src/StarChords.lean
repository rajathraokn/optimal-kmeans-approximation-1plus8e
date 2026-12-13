import StarCoordinates
import PlannedEstimator

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansStageA KMeansChordObjective KMeansSignedGrid KMeansPlannedEstimator
open scoped BigOperators

variable [LinearOrder ι]
def statistic (A : Finset ι) (β q : Point ι) (g v w : ℚ) : Term ι where
  weight := w
  shift := g*(∑ i ∈ A,(⌊q i⌋₊:ℚ))-v
  coeff := fun i => g/β i
  indices := A.sort (· ≤ ·)

theorem sorted_sum (A : Finset ι) (f : ι → ℚ) :
    ((A.sort (· ≤ ·)).map f).sum=∑ i ∈ A,f i := by
  simpa only [Finset.sort_toFinset] using (List.sum_toFinset f (A.sort_nodup (· ≤ ·))).symm

/-- The normalized affine statistic has exactly the specified unnormalized
count on every point of the rounding box, including its initial point. -/
theorem statistic_value (A : Finset ι) (β q y : Point ι) (g v w : ℚ) :
    let t := statistic A β q g v w
    t.shift+affineValue t.coeff y t.indices=g*(∑ i ∈ A,raw β q y i)-v := by
  simp only [statistic,affineValue,sorted_sum,raw,Finset.sum_add_distrib,mul_add]
  rw [Finset.mul_sum A (fun i => y i/β i) g]
  have eq := Finset.sum_congr (s₁:=A) (s₂:=A) rfl (fun i (_ : i ∈ A) =>
    (show (g/β i)*y i=g*(y i/β i) by ring))
  linarith only [eq]

theorem statistic_initial (A : Finset ι) (β q : Point ι) (g v w : ℚ)
    (pos : ∀ i ∈ A,0<β i) (nn : ∀ i ∈ A,0≤q i) :
    let t := statistic A β q g v w
    (square (width β q) t.coeff t.shift t.indices).eval (start β q)≤
      (g*(∑ i ∈ A,q i)-v)^2+g^2*(∑ i ∈ A,q i) := by
  have eq (i : ι) (hi : i ∈ A) : raw β q (start β q) i=q i := by
    dsimp [raw,start,KMeansBundleClosing.remainder]
    field_simp [(pos i hi).ne']
    ring

  have init := statistic_value A β q (start β q) g v w
  rw [Finset.sum_congr rfl eq] at init
  simpa only [sorted_sum, statistic] using planned_square g β q (A.sort (· ≤ ·))
    (fun i hi => pos i (by simpa using hi)) (fun i hi => nn i (by simpa using hi)) _ _ init

theorem statistic_valid (A : Finset ι) (β q : Point ι) (g v w : ℚ) (hg : 0≤g) (hw : 0≤w)
    (pos : ∀ i ∈ A,0<β i) :
    let t := statistic A β q g v w
    0≤t.weight ∧ t.indices.Nodup ∧ ∀ i ∈ t.indices,∀ j ∈ t.indices,0≤t.coeff i*t.coeff j := by
  exact ⟨hw,A.sort_nodup _,fun i hi j hj => mul_nonneg
    (div_nonneg hg (pos i (by simpa [statistic] using hi)).le)
    (div_nonneg hg (pos j (by simpa [statistic] using hj)).le)⟩

variable [LinearOrder κ]
end KMeansStarPlan
