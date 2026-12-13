import PhysicalRows

namespace KMeansPhysicalCopies
open KMeansFCI KMeansPhysicalGenerator
open scoped BigOperators Classical
noncomputable section

private def linearSum {T I : Type*} [Fintype T] (m : T → ℝ)
    (f : T → (I → ℝ) →ₗ[ℝ] ℝ) : (I → ℝ) →ₗ[ℝ] ℝ := ∑ t, m t • f t

private theorem linearSum_apply {T I : Type*} [Fintype T] (m : T → ℝ)
    (f : T → (I → ℝ) →ₗ[ℝ] ℝ) (v : I → ℝ) :
    linearSum m f v = integrate m (fun t => f t v) := by
  simp [linearSum,integrate,avg,LinearMap.sum_apply]

private def unitAt {I : Type*} (i j : I) : ℝ := if j=i then 1 else 0

private theorem positive_coordinates {I : Type*} [Fintype I] (L U : (I → ℝ) →ₗ[ℝ] ℝ)
    (one : ∀ i : I, L (unitAt i) ≤ U (unitAt i))
    (v : I → ℝ) (pos : ∀ i, 0≤v i) : L v ≤ U v := by
  have split : v = ∑ i : I, v i • unitAt i := by
    funext j
    simp [Finset.sum_apply,unitAt]
  conv_lhs => rw [split,map_sum]
  conv_rhs => rw [split,map_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [map_smul,smul_eq_mul] using mul_le_mul_of_nonneg_left (one i) (pos i)

/-- The square moment of the erased cost is linear in target prices.
The rational graph certificate on coordinate indicators therefore bounds
the actual graph law for arbitrary nonnegative real target prices. -/
theorem mixed_prices [SamplingOrder F] (S : State F J Δ) (geom : Geometry F) (clock : Clock Δ)
    (I E : Finset (Copy F Δ)) (isub : I ⊆ S.active) (esub : E ⊆ S.active)
    (g : ℝ) (scale : g*(Δ:ℝ)=1) (c : Copy F Δ → ℝ)
    (nn : ∀ i ∈ I, 0≤c i) :
    let M := graphLaw S geom clock
    let edge := fun n i h => edgeBit S.active (indexVal M n) i h
    let q := realQ S.active geom clock
    integrate (indexWt M) (fun n => integrate (fun _ : E => g) (fun h =>
      (integrate (fun _ : I => g) (fun i => edge n i.1 h.1))*
      (integrate (fun _ : I => g) (fun i => c i.1*edge n i.1 h.1)))) ≤
      integrate (fun _ : I => g) (fun i => integrate (fun _ : I => g) (fun j =>
        (integrate (fun _ : E => g) (fun h => q i.1 h.1*q j.1 h.1))*c j.1))+
        g*oldCost g c I := by
  let M := graphLaw S geom clock
  let edge := fun n i h => edgeBit S.active (indexVal M n) i h
  let q := realQ S.active geom clock
  let ev (i : I) : (I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let L : (I → ℝ) →ₗ[ℝ] ℝ := linearSum (indexWt M) fun n => linearSum (fun _ : E => g) fun h =>
    (integrate (fun _ : I => g) (fun i => edge n i.1 h.1)) •
    linearSum (fun _ : I => g) (fun i => edge n i.1 h.1 • ev i)
  let U : (I → ℝ) →ₗ[ℝ] ℝ := (linearSum (fun _ : I => g) fun i => linearSum (fun _ : I => g) fun j =>
    (integrate (fun _ : E => g) (fun h => q i.1 h.1*q j.1 h.1)) • ev j) +
    g • linearSum (fun _ : I => g) ev
  have formulas (v : Copy F Δ → ℝ) :
      L (fun i => v i.1) = integrate (indexWt M) (fun n => integrate (fun _ : E => g) (fun h =>
        (integrate (fun _ : I => g) (fun i => edge n i.1 h.1))*
        (integrate (fun _ : I => g) (fun i => v i.1*edge n i.1 h.1)))) ∧
      U (fun i => v i.1) = integrate (fun _ : I => g) (fun i => integrate (fun _ : I => g) (fun j =>
        (integrate (fun _ : E => g) (fun h => q i.1 h.1*q j.1 h.1))*v j.1))+g*oldCost g v I := by
    constructor
    · simp [L,linearSum_apply,ev,mul_comm]
    · simp only [U,linearSum_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        ev,LinearMap.proj_apply]
      rw [integral_on I g v]
      rfl
  change _ ≤ _ 
  rw [← (formulas c).1,← (formulas c).2]
  apply positive_coordinates L U _ _ (fun i => nn i.1 i.2)
  intro k
  let u := fun h : Copy F Δ => if h=k.1 then (1:ℚ) else 0
  let v : Copy F Δ → ℝ := fun h => (u h:ℝ)
  have imp : unitAt k = fun i : I => v i.1 := by
    funext i
    by_cases e : i=k
    · subst i; simp [v,u,unitAt]
    · have diff : i.1 ≠ k.1 := fun w => e (Subtype.ext w)
      simp [v,u,unitAt,e,diff]
  rw [imp,(formulas v).1,(formulas v).2]
  let gq := 1/(Δ:ℚ)
  have d0 : 0<(Δ:ℚ) := by exact_mod_cast clock.positive
  have dq : gq*(Δ:ℚ)=1 := by dsimp [gq]; field_simp
  have dr : (0:ℝ)<Δ := by exact_mod_cast clock.positive
  have geq : (gq:ℝ)=g := by
    apply mul_right_cancel₀ dr.ne'
    rw [scale]
    exact_mod_cast dq
  have uq i (_hi : i ∈ I) : 0≤u i := by dsimp [u]; split <;> norm_num
  have h := real_mixed_bound S geom clock I E isub esub gq u (by dsimp [gq]; positivity) uq dq
  simp only [geq] at h
  exact h

#print axioms mixed_prices
end
end KMeansPhysicalCopies
