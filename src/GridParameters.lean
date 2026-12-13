import GridPrecision

namespace KMeansGridPrecision

/-- Rational constants used in GP.11–GP.13, with an upper bound σ for the
square root and the exact rational smoothing parameter ν. -/
structure Parameters (Δ : ℕ) (h : ℚ) where
  δ : ℚ
  M : ℚ
  T : ℚ
  γ : ℚ
  σ : ℚ
  ν : ℚ
  delta : 0<δ ∧ δ≤1/4
  length : 8/δ≤M ∧ 8*M/δ≤T
  boost : 0<γ ∧ γ≤1
  smooth : 0<ν ∧ σ/2≤ν ∧ ν≤σ
  mass : 0<1-1/(δ*M)
  deficit : (1+γ)*(1/(δ*M)^2)≤1/4
  far_bound :
    let a := 2*M/(δ*T)
    let b := 2*M/T
    max (1/(1-1/(δ*M))) ((1+2*δ/(1-b-δ))^2)*((1+a)/(1-a))^2+
      4*γ*((1+b+δ)/δ)^2 ≤ 1+h/4
  near_bound : 1/(1-1/(δ*M))+(5/4)*(2*M+(1+δ)*T)^2*σ≤1+h/4
  variance :
    let g := 1/(Δ:ℚ)
    let K := 1/(1-1/(δ*M))
    2*g+2*K^2*(γ^2+g*(1+γ))+g*K≤σ^2
  penalty_bound : 16*(1/(Δ:ℚ))*(1+γ)/γ≤h/4

theorem parameters_exist (h : ℚ) (hp : 0<h) :
    ∃ n : ℕ, 2≤n ∧ ∀ Δ ≥ n, Nonempty (Parameters Δ h) := by
  obtain ⟨r,rp,ru,fb,nb,pb⟩ := usable_parameter h hp
  let M := 8/r^2
  let T := 64/r^4
  let γ := r^12
  let N := max 2 ⌈1/(γ^2)⌉₊
  have gp : 0<γ := pow_pos rp _
  have g1 : γ≤1 := pow_le_one₀ rp.le (by linarith)
  have r1 : r≤1 := by linarith
  have pm : 0<M := by dsimp [M]; positivity
  have pt : 0<T := by dsimp [T]; positivity
  have fee : 1/(r*M)=r/8 := by dsimp [M]; field_simp
  have lam1 : 2*M/(r*T)=r/4 := by dsimp [M,T]; field_simp; ring
  have lam2 : 2*M/T=r^2/4 := by dsimp [M,T]; field_simp; ring
  have cost : (5/4)*(2*M+(1+r)*T)^2*(6*γ)=(5/4)*6*(16*r^2+64*(1+r))^2*r^4 := by
    dsimp [M,T,γ]; field_simp; ring
  have tail : 4*γ*((1+r^2/4+r)/r)^2 = 4*r^10*(1+r^2/4+r)^2 := by dsimp [γ]; field_simp
  refine ⟨N,le_max_left ..,?_⟩
  intro Δ large
  let g := 1/(Δ:ℚ)
  have big : 2≤Δ := (le_max_left ..).trans large
  have dp : (0:ℚ)<Δ := by exact_mod_cast (show 0<Δ by omega)
  have cap : 1/γ^2 ≤ (Δ:ℚ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right ..).trans large)
  have fine : g ≤ γ^2 := (div_le_iff₀ dp).mpr (by
    have := (div_le_iff₀ (sq_pos_of_pos gp)).mp cap
    simpa only [mul_comm (γ^2)] using this)
  have fg : 0<g := div_pos one_pos dp
  refine ⟨⟨r,M,T,γ,6*γ,3*γ,⟨rp,ru.le⟩,⟨?_,?_⟩,⟨gp,g1⟩,
    ⟨by positivity,by linarith only,by linarith only [gp]⟩,?_,?_,?_,?_,?_,?_⟩⟩
  · apply (div_le_iff₀ rp).mpr
    change 8≤(8/r^2)*r
    rw [show (8/r^2)*r=8/r by field_simp]
    exact (le_div_iff₀ rp).mpr (by linarith)
  · have eq : 8*M/r=64/r^3 := by dsimp [M]; field_simp; ring
    rw [eq]
    apply div_le_div_of_nonneg_left (by norm_num) (pow_pos rp _)
    calc
      r^4=r^3*r := by ring
      _ ≤ r^3 := mul_le_of_le_one_right (pow_nonneg rp.le _) r1
  · rw [fee]; linarith
  · rw [← one_div_pow,fee]
    have b : (r/8)^2 ≤ (1/8:ℚ)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    nlinarith only [mul_le_mul (by linarith only [g1] : 1+γ≤2) b (sq_nonneg _) (by norm_num)]
  · dsimp only
    rw [lam1,lam2,fee,tail]
    exact fb.le
  · rw [fee,cost]; exact nb.le
  · dsimp only
    rw [fee]
    exact variance_bound r g rp ru fg.le fine
  · calc
      _ ≤ 16*γ^2*(1+γ)/γ := by gcongr
      _ = penalty r := by dsimp [penalty,γ]; field_simp
      _ ≤ _ := pb.le

#print axioms parameters_exist
end KMeansGridPrecision
