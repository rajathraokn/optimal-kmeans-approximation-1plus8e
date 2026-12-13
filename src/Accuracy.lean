import KMeansAccumulation
import GridArithmetic

/-! Explicit accuracy choices for (29)–(32). Using a square dyadic grid
and horizon 2√Δ avoids an implicit fixed point between the preparation
and survival requirements. All tolerances that the algorithm uses can
be chosen rational below the real bounds. -/
namespace KMeansAccuracy
noncomputable section

/-- A grid can satisfy any prescribed preparation lower bound while both
(Λ+1)4/Δ and the exponentially small terminal loss 25Δe^(-Λ/2)
fit in a prescribed error allowance. Λ is an integer here. -/
theorem grid_horizon (minGrid : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ (s N : ℕ), let Δ := 2^s
      minGrid ≤ Δ ∧ 1 ≤ Δ ∧ 1 ≤ N ∧
        (2*(N:ℝ)+1)*(4/(Δ:ℝ))+25*(Δ:ℝ)*Real.exp (-(2*(N:ℝ))/2) ≤ η := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max (minGrid:ℝ) (max 1 (612/η))) (by norm_num : (1:ℝ)<2)
  let N := 2^m
  have nR : (N:ℝ)=(2:ℝ)^m := by norm_cast
  have g : (minGrid:ℝ) ≤ N := (le_max_left ..).trans (nR ▸ hm.le)
  have both : max 1 (612/η) ≤ (N:ℝ) := (le_max_right ..).trans (nR ▸ hm.le)
  have n : (1:ℝ) ≤ N := (le_max_left ..).trans both
  have npos : (0:ℝ) < N := by linarith
  have acc : 612/η ≤ (N:ℝ) := (le_max_right ..).trans both
  have size : (2:ℕ)^(m+m)=N^2 := by dsimp [N]; rw [pow_add,pow_two]
  have term := Real.pow_div_factorial_le_exp (N:ℝ) npos.le 4
  norm_num [Nat.factorial] at term
  have expo : Real.exp (-(N:ℝ)) ≤ 24/(N:ℝ)^4 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (pow_pos npos 4)]
    linarith only [term]
  have errors : (2*(N:ℝ)+1)*(4/(N:ℝ)^2)+25*(N:ℝ)^2*Real.exp (-(N:ℝ)) ≤ 612/N := by
    have hh := mul_le_mul_of_nonneg_left expo (by positivity : 0 ≤ 25*(N:ℝ)^2)
    calc
      _ ≤ (2*(N:ℝ)+1)*(4/(N:ℝ)^2)+25*(N:ℝ)^2*(24/(N:ℝ)^4) := by linarith only [hh]
      _ = (8*(N:ℝ)+604)/(N:ℝ)^2 := by field_simp [npos.ne']; ring
      _ ≤ 612/N := (div_le_div_iff₀ (sq_pos_of_pos npos) npos).mpr (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr n) npos.le])
  refine ⟨m+m,N,?_⟩
  rw [size]
  have nNat : 1 ≤ N := by exact_mod_cast n
  have minN : minGrid ≤ N := by exact_mod_cast g
  refine ⟨minN.trans (by nlinarith only [Nat.mul_le_mul_left N nNat]),Nat.one_le_pow _ _ nNat,nNat,?_⟩
  push_cast
  rw [show -(2*(N:ℝ))/2 = -(N:ℝ) by ring]
  exact errors.trans ((div_le_iff₀ npos).mpr (by linarith only [(div_le_iff₀ hη).mp acc,mul_comm (N:ℝ) η]))

/-- After Δ and Λ are fixed, arbitrarily restrictive positive upper
bounds on the taper, unbalance and time step may still be imposed. -/
theorem perturbations (Λ Δ C D η : ℝ) (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hη : 0 < η) (z₀ p₀ : ℝ) (hz : 0<z₀) (hp : 0<p₀)
    (stepLimit : ℚ → ℝ) (hs : ∀ p : ℚ, 0<p → 0<stepLimit p) :
    ∃ z p l : ℚ, 0<z ∧ (z:ℝ)<z₀ ∧ 0<p ∧ (p:ℝ)<p₀ ∧ 0<l ∧ (l:ℝ)<stepLimit p ∧ (l:ℝ) ≤ 1 ∧
      (Λ+1)*C*z+D*(Λ+1)*((p:ℝ)+l)*Δ ≤ η := by
  let scale := 1+(Λ+1)*C+2*(D*(Λ+1)*Δ)
  have d0 : 0 ≤ Δ := by linarith
  have hscale : 0 < scale := by dsimp [scale]; positivity
  let tol := η/scale
  have htol : 0<tol := div_pos hη hscale
  obtain ⟨z,zp,zl⟩ := exists_rat_btwn (lt_min hz htol)
  obtain ⟨p,pp,pl⟩ := exists_rat_btwn (lt_min hp htol)
  have ppos : 0<p := by exact_mod_cast pp
  obtain ⟨l,lp,ll⟩ := exists_rat_btwn (lt_min (hs p ppos) (lt_min htol (by norm_num : (0:ℝ)<1)))
  obtain ⟨zmax,zt⟩ := lt_min_iff.mp zl
  obtain ⟨pmax,pt⟩ := lt_min_iff.mp pl
  obtain ⟨lmax,ll'⟩ := lt_min_iff.mp ll
  obtain ⟨ltol,l1⟩ := lt_min_iff.mp ll'
  refine ⟨z,p,l,by exact_mod_cast zp,zmax,ppos,pmax,by exact_mod_cast lp,lmax,l1.le,?_⟩
  have cn : 0 ≤ (Λ+1)*C := by positivity
  have dn : 0 ≤ D*(Λ+1)*Δ := by positivity
  have eq : scale*tol=η := by dsimp [tol]; field_simp
  dsimp only [scale] at eq
  nlinarith only [eq,htol,mul_le_mul_of_nonneg_left zt.le cn,
    mul_le_mul_of_nonneg_left pt.le dn,mul_le_mul_of_nonneg_left ltol.le dn]

theorem discrete_horizon (Λ l : ℝ) (hΛ : 0 ≤ Λ) (hl : 0<l) (l1 : l ≤ 1) :
    Λ ≤ (⌈Λ/l⌉₊:ℝ)*l ∧ (⌈Λ/l⌉₊:ℝ)*l ≤ Λ+1 := by
  refine ⟨(div_le_iff₀ hl).mp (Nat.le_ceil _),?_⟩
  have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hΛ hl.le)).le hl.le
  rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at h
  linarith

/-- A dyadic floor radius satisfying (31a) on every positive LP value. -/
theorem floor_radius (L η : ℝ) (C : ℕ) (hL : 0<L) (hη : 0<η) (hC : 0<C) :
    ∃ r : ℚ, 0<r ∧ (η*L)/(4*C) < (r:ℝ)^2 ∧ (r:ℝ)^2 ≤ η*L/C := by
  let a := η*L/(C:ℝ)
  have cp : (0:ℝ)<C := by exact_mod_cast hC
  have ap : 0<a := div_pos (mul_pos hη hL) cp
  let s := Real.sqrt a
  have sp : 0<s := Real.sqrt_pos.mpr ap
  have sq : s^2=a := Real.sq_sqrt ap.le
  obtain ⟨_,r,_,lo,hi⟩ := KMeansGrid.dyadic_between s sp
  have rp : (0:ℝ)<r := by linarith
  have small := mul_pos (sub_pos.mpr lo) (show 0<(r:ℝ)+s/2 by linarith)
  have large := pow_le_pow_left₀ rp.le hi.le 2
  refine ⟨r,by exact_mod_cast rp,?_,large.trans_eq sq⟩
  rw [show η*L/(4*(C:ℝ))=a/4 by dsimp [a]; ring]
  nlinarith only [small,sq]

/-- The probability loss and both preparation factors fit in ε/2
simultaneously. The tolerance can be rational even for real ε. -/
theorem leaf_tolerance (a ε : ℝ) (ha : 0 ≤ a) (hε : 0<ε) :
    ∃ d : ℚ, 0<d ∧ (d:ℝ)<1/4 ∧
      ((a+d)*(1+(d:ℝ))^2+(d:ℝ)^2)/(1-d) ≤ a+ε/2 := by
  let B := 4*a+6+ε
  have bp : 0<B := by dsimp [B]; linarith
  obtain ⟨d,pos,l⟩ := exists_rat_btwn (lt_min (by norm_num : (0:ℝ)<1/4) (div_pos hε (mul_pos (by norm_num : (0:ℝ)<4) bp)))
  obtain ⟨small,limit⟩ := lt_min_iff.mp l
  have bound := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) bp)).mp limit
  have d2 := mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ 1 by linarith) pos.le
  have d3 := mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ 1 by linarith) (sq_nonneg (d:ℝ))
  have da := mul_le_mul_of_nonneg_left d2 ha
  dsimp only [B] at bound
  refine ⟨d,by exact_mod_cast pos,small,(div_le_iff₀ (show 0 < 1-(d:ℝ) by linarith)).mpr ?_⟩
  nlinarith only [bound,d2,d3,da,pos,hε,mul_nonneg ha pos.le,mul_nonneg hε.le pos.le]

#print axioms grid_horizon
#print axioms perturbations
#print axioms leaf_tolerance
end
end KMeansAccuracy
