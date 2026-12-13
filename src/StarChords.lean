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
/-- The initial squared discrepancy at an actual target star support. With
v=c this is the near-client term. With v=(1+γ)c it is the penalty term. -/
theorem target_chord (F : Finset ι) (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (y : Point ι) (γ v w : ℚ) (Δ : ℕ) (dp : 0<Δ) (s : κ) (hs : s ∈ S)
    (contained : ∀ t ∈ S,unit t ⊆ F) (maps : ∀ i ∈ F,owner i ∈ S.insertNone)
    (nn : ∀ e ∈ coordinates F S owner,0≤wt unit owner y γ e) :
    let E := coordinates F S owner
    let A := E.filter (fun e => s ∈ targets S unit owner e)
    let β := weight (signed S unit owner)
    let q := fun e => (Δ:ℚ)*wt unit owner y γ e
    let g := 1/(Δ:ℚ)
    let t := statistic A β q g v w
    let z := (1+γ)*deficit unit owner y s
    (square (width β q) t.coeff t.shift t.indices).eval (start β q) ≤ (z-v)^2+g*z := by
  dsimp only
  let E := coordinates F S owner
  let A := E.filter (fun e => s ∈ targets S unit owner e)
  let β := weight (signed S unit owner)
  let q := fun e => (Δ:ℚ)*wt unit owner y γ e
  have dn : (0:ℚ)<Δ := by exact_mod_cast dp
  have bp (e) (_ : e ∈ A) : 0<β e := by dsimp [β,weight]; split <;> rename_i h <;> linarith
  have sup : (∑ e ∈ A,wt unit owner y γ e)=(1+γ)*deficit unit owner y s := by
    rw [show A=E.filter _ from rfl,Finset.sum_filter,coordinate_sum]
    exact target_supply F S unit owner y γ contained maps s hs
  have units : (∑ e ∈ A,q e)=(Δ:ℚ)*((1+γ)*deficit unit owner y s) := by
    rw [← sup,Finset.mul_sum]
  apply (statistic_initial A β q _ _ w bp (fun e he => mul_nonneg dn.le (nn e (Finset.mem_filter.mp he).1))).trans
  rw [units]
  apply le_of_eq
  field_simp [dn.ne']

#print axioms target_chord
end KMeansStarPlan
