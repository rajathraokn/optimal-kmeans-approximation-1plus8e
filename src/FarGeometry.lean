import RepresentativeBundles

/-! GP.23–GP.25 geometric comparisons for nearest units and bundle
transport. Facilities may coincide in the ambient distance. -/
namespace KMeansFarGrid
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

theorem exchange (S T : Finset ι) (y price : ι → ℚ) (low high B : ℚ)
    (hy : ∀ i ∈ S ∪ T, 0 ≤ y i) (hp : ∀ i ∈ S ∩ T, 0 ≤ price i)
    (same : ∑ i ∈ S,y i=∑ i ∈ T,y i) (one : 1 ≤ B)
    (cheap : ∀ i ∈ S, i ∉ T → price i ≤ high) (costly : ∀ i ∈ T, i ∉ S → low ≤ price i)
    (ratio : high ≤ B*low) : (∑ i ∈ S,y i*price i) ≤ B*(∑ i ∈ T,y i*price i) := by
  let A := S∩T
  have asub : A ⊆ S := Finset.inter_subset_left
  have bsub : A ⊆ T := Finset.inter_subset_right
  have t (R : Finset ι) (sub : A ⊆ R) (f : ι → ℚ) :
      (∑ i ∈ R,f i)=(∑ i ∈ R \ A,f i)+∑ i ∈ A,f i := (Finset.sum_sdiff sub).symm
  have equal : (∑ i ∈ S \ A,y i)=(∑ i ∈ T \ A,y i) := by
    linarith only [t S asub y,t T bsub y,same]
  have paid : (∑ i ∈ S \ A,y i*price i) ≤ B*(∑ i ∈ T \ A,y i*price i) := by
    calc
      _ ≤ ∑ i ∈ S \ A,y i*high := by
        apply Finset.sum_le_sum
        intro i hi
        have ⟨ins,out⟩ := Finset.mem_sdiff.mp hi
        exact mul_le_mul_of_nonneg_left (cheap i ins (fun ht => out (Finset.mem_inter.mpr ⟨ins,ht⟩)))
          (hy i (Finset.mem_union_left _ ins))
      _ = (∑ i ∈ T \ A,y i)*high := by rw [← Finset.sum_mul,equal]
      _ ≤ (∑ i ∈ T \ A,y i)*(B*low) := mul_le_mul_of_nonneg_left ratio (Finset.sum_nonneg
          fun i hi => hy i (Finset.mem_union_right _ (Finset.mem_sdiff.mp hi).1))
      _ = B*(∑ i ∈ T \ A,y i*low) := by rw [← Finset.sum_mul]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Finset.sum_le_sum
        intro i hi
        have ⟨ins,out⟩ := Finset.mem_sdiff.mp hi
        exact mul_le_mul_of_nonneg_left (costly i ins (fun hs => out (Finset.mem_inter.mpr ⟨hs,ins⟩)))
          (hy i (Finset.mem_union_right _ ins))
  have interPos : 0 ≤ ∑ i ∈ A, y i*price i := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hy i (Finset.mem_union_left _ (asub hi))) (hp i hi)
  have both := mul_le_mul_of_nonneg_right one interPos
  rw [t S asub,t T bsub,mul_add]
  linarith

/-- The order of the representative's nearest unit gives its inner
radius on S and its outer separation from every piece of T outside S. -/
theorem far_exchange (S T : Finset ι) (y ds dj : ι → ℚ) (R D lam : ℚ)
    (hy : ∀ i ∈ S ∪ T, 0 ≤ y i) (hd : ∀ i ∈ S ∪ T, 0 ≤ dj i)
    (same : ∑ i ∈ S,y i=∑ i ∈ T,y i) (inside : ∀ i ∈ S,ds i ≤ R)
    (outside : ∀ i ∈ T,i ∉ S → R ≤ ds i)
    (tri1 : ∀ i ∈ S,dj i ≤ ds i+D) (tri2 : ∀ i ∈ T,ds i ≤ dj i+D)
    (hR : 0≤R) (hD : 0≤D) (hl : 0≤lam) (small : lam<1) (close : D≤lam*R) :
    (∑ i ∈ S,y i*(dj i)^2) ≤ ((1+lam)/(1-lam))^2*(∑ i ∈ T,y i*(dj i)^2) := by
  let b := (1+lam)/(1-lam)
  have den : 0<1-lam := by linarith
  have bone : 1≤b := (one_le_div den).mpr (by linarith)
  have radius : 0≤R-D := by nlinarith only [close,mul_le_mul_of_nonneg_right small.le hR]
  have ratio : (R+D)^2≤b^2*(R-D)^2 := by
    have comp : R+D ≤ b*(R-D) := by
      dsimp [b]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ den).mpr
      nlinarith only [close]
    have := pow_le_pow_left₀ (add_nonneg hR hD) comp 2
    simpa [mul_pow] using this
  apply exchange S T y (fun i => (dj i)^2) ((R-D)^2) ((R+D)^2) (b^2) hy
    (fun _ _ => sq_nonneg _) same (by nlinarith only [bone,sq_nonneg (b-1)]) _ _ ratio
  · intro i hi _
    exact pow_le_pow_left₀ (hd i (Finset.mem_union_left _ hi))
      (by linarith only [tri1 i hi,inside i hi]) 2
  · intro i hi hs
    exact pow_le_pow_left₀ radius (by linarith only [tri2 i hi,outside i hi hs]) 2

/-- All pieces in a second representative's bundle can replace a former
piece of that bundle at the type-(ii) transport factor from GP.25. -/
theorem transported (dji dji' dsi dij' D δ lam : ℚ)
    (hδ : 0 ≤ δ) (den : 0 < 1-lam-δ) (close : D≤lam*dsi)
    (old : (1-δ)*dsi≤dji+D) (inner : dij'≤2*δ*dsi)
    (triangle : dji'≤dji+dij') (pos : 0≤dji') :
    dji'^2≤(1+2*δ/(1-lam-δ))^2*dji^2 := by
  have low : (1-lam-δ)*dsi≤dji := by nlinarith only [old,close]
  have dist : dsi≤dji/(1-lam-δ) := (le_div_iff₀ den).mpr (by simpa only [mul_comm dsi] using low)
  have final : dji'≤(1+2*δ/(1-lam-δ))*dji := by
    have large := mul_le_mul_of_nonneg_left dist (show 0≤2*δ by linarith)
    linarith only [triangle,inner,large, show (1+2*δ/(1-lam-δ))*dji=dji+2*δ*(dji/(1-lam-δ)) by ring]
  simpa only [mul_pow] using pow_le_pow_left₀ pos final 2

#print axioms far_exchange
#print axioms transported
end KMeansFarGrid
