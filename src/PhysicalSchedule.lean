import PhysicalRates

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped BigOperators Classical
noncomputable section

theorem horizon_tick (n r : ℕ) (ℓ H : ℝ) (tick : 0≤ℓ) (stage : r<n) (bound : (n:ℝ)*ℓ≤H) :
    (r:ℝ)*ℓ + ℓ ≤ H :=
  by
    have h : (↑r + 1 : ℝ) ≤ ↑n := by exact_mod_cast Nat.succ_le_of_lt stage
    have h' : (↑r + 1 : ℝ) * ℓ ≤ ↑n * ℓ := mul_le_mul_of_nonneg_right h tick
    have : ↑r * ℓ + ℓ ≤ ↑n * ℓ := by simpa [add_comm, add_left_comm, add_assoc, one_mul, mul_add, add_mul] using h'
    exact le_trans this bound

theorem tick_normalization (Δ : ℕ) (dp : 0<Δ) (ℓ : ℚ) :
    (2*ℓ/(Δ:ℚ))*(Δ:ℚ)=2*ℓ :=
  by
    have h : (Δ : ℚ) ≠ 0 := by
      exact_mod_cast dp.ne'
    simpa using (div_mul_cancel₀ (2 * ℓ) h)

structure Schedule (Δ : ℕ) (h : ℝ) where
  rounds : ℕ
  ℓ : ℚ
  φ : ℚ
  ζ : ℚ
  η : ℝ
  Λ : ℝ
  clock : ℕ → Clock Δ
  tick_pos : 0<ℓ
  tick_upper : ℓ≤1
  boost_pos : 0<φ
  z_pos : 0<ζ
  z_max : ζ≤1/2
  eta_pos : 0<η
  horizon : 0≤Λ ∧ Λ≤(rounds:ℝ)*(ℓ:ℝ) ∧ (rounds:ℝ)*(ℓ:ℝ)≤Λ+1
  fixed_tick : ∀ r, (clock r).ℓ=ℓ
  fixed_boost : ∀ r, (clock r).φ=φ
  positive_prob : ∀ r, 0<(clock r).p
  count_small : ∀ r, 8*(clock r).p*(Δ:ℚ)^2≤φ
  taper : ∀ r, |((clock r).τ:ℝ)-(21/25*KMeansClock.slope (xclock ((r:ℝ)*(ℓ:ℝ))))|≤(ζ:ℝ)
  clock_fine : (ℓ:ℝ)<tickLimit (Λ+1) η eta_pos
  step_small : let g := 1/(Δ:ℝ)
               (13+1/g)*(Δ:ℝ)^2*(2*(ℓ:ℝ))+(62+η)*(ℓ:ℝ)≤min 1 (4*Real.exp (-1)*g/(1+1/g))
  value_error : (Λ+1)*valueRate Δ (1/(Δ:ℝ)) ζ η ℓ + (Λ+1)*radiusRate Δ φ ℓ*(Δ:ℝ)
    +25*(Δ:ℝ)*Real.exp (-Λ/2)≤h
  floor_error : (Λ+1)*radiusRate Δ φ ℓ+25*Real.exp (-Λ/2)≤h

theorem rational_taper_below (v z : ℝ) (vp : 0<v) (vz : v≤1/2) (zp : 0<z) :
    ∃ q : ℚ, 0<q ∧ q≤1/2 ∧ |(q:ℝ)-v| ≤ z := by
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn (max_lt vp (by linarith : v-z<v))
  have p := (le_max_left 0 (v-z)).trans_lt lo
  have above := (le_max_right 0 (v-z)).trans_lt lo
  have hq : (q:ℝ)≤(((1/2:ℚ)):ℝ) := by norm_num; exact hi.le.trans vz
  exact ⟨q,by exact_mod_cast p,by exact_mod_cast hq,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem taper_at (t z : ℝ) (ht : 0≤t) (hz : 0<z) :
    ∃ q : ℚ, 0<q ∧ q≤1/2 ∧ |(q:ℝ)-(21/25*KMeansClock.slope (xclock t))|≤z := by
  have ranges := clock_ranges t ht
  have lo := ranges.2.2.1
  have hi := ranges.2.2.2
  unfold KMeansClock.B at lo hi
  exact rational_taper_below _ z
    (by linarith only [lo,Real.exp_pos (-1)]) (by linarith only [hi]) hz

theorem setup_clock (Δ : ℕ) (dp : 0<Δ) (φ l τ : ℚ) (fp : 0<φ) (f1 : φ≤1) (lp : 0<l)
    (fine : l≤φ/(16*(Δ:ℚ))) (tau : 0<τ ∧ τ≤1/2) :
    ∃ c : Clock Δ, c.τ=τ ∧ c.ℓ=l ∧ c.φ=φ ∧ 0<c.p ∧ 8*c.p*(Δ:ℚ)^2≤φ := by
  let D := (Δ:ℚ)
  let p := 2*l/D
  have d0 : 0<D := by dsimp [D]; exact_mod_cast dp
  have d1 : 1≤D := by dsimp [D]; exact_mod_cast dp
  have pp : 0<p := by dsimp [p]; positivity
  have rate : p*D=2*l := tick_normalization Δ dp l
  have critical : 8*p*D^2≤φ := by
    have low := (le_div_iff₀ (by positivity : 0<16*D)).mp fine
    calc
      _ = 16*l*D := by linear_combination 8*D*rate
      _ ≤ _ := by linarith only [low]
  have sq : 1≤D^2 := one_le_pow₀ d1
  have pmax := mul_le_mul_of_nonneg_left sq (by positivity : 0≤8*p)
  have legal : p*(1+φ)≤1 := by
    have h := mul_le_mul_of_nonneg_left f1 pp.le
    nlinarith only [pmax,critical,f1,h,pp]
  let c : Clock Δ := ⟨τ,1,p,φ,l,dp,tau,pp.le,⟨fp.le,f1⟩,legal,rate,lp.le,
    by change 4*D^2*p≤1/2; linarith only [critical,f1]⟩
  exact ⟨c,rfl,rfl,rfl,pp,critical⟩

theorem schedule_exists (minGrid : ℕ) (h : ℝ) (hp : 0<h) :
    ∃ s : ℕ, minGrid≤2^s ∧ Nonempty (Schedule (2^s) h) := by
  obtain ⟨s,N,large,ds,_,initialLoss⟩ := KMeansAccuracy.grid_horizon minGrid (h/4) (by positivity)
  let Δ := 2^s
  let D := (Δ:ℝ)
  let g := 1/D
  let Λ := 2*(N:ℝ)
  have dp : 0<Δ := ds
  have d1 : 1≤D := by dsimp [D]; exact_mod_cast ds
  have dn : 0<D := lt_of_lt_of_le zero_lt_one d1
  have gp : 0<g := by dsimp [g]; positivity
  have Λn : 0≤Λ := by dsimp [Λ]; positivity
  let H := Λ+1
  have H0 : 0<H := by dsimp [H]; positivity
  let η := min (1/2) (h/(4*H))
  have ep : 0<η := lt_min (by norm_num) (by positivity)
  have e1 : η≤1 := (min_le_left ..).trans (by norm_num)
  have et : H*η≤h/4 := by
    have u := (le_div_iff₀ (by positivity : 0<4*H)).mp (min_le_right (1/2:ℝ) (h/(4*H)))
    dsimp only [η]; linarith only [u]
  let guard := min 1 (4*Real.exp (-1)*g/(1+1/g))
  have guardP : 0<guard := lt_min one_pos (by positivity)
  let denom := 2*(13+1/g)*D^2+63
  have md : 0<denom := by dsimp [denom]; positivity
  let limit := fun f : ℚ => min (tickLimit H η ep) (min (guard/denom) ((f:ℝ)/(16*D)))
  have limpos (f:ℚ) (fp : 0<f) : 0<limit f := by
    have fr : (0:ℝ)<f := by exact_mod_cast fp
    exact lt_min (tickLimit_pos ..) (lt_min (div_pos guardP md) (by positivity))
  let C := 650*D^4+64*D^2
  have cp : 0≤C := by dsimp [C]; positivity
  obtain ⟨z,f,l,zp,zmax,fp,fmax,lp,lfine,l1,extra⟩ := KMeansAccuracy.perturbations Λ D 153 C (h/2)
    Λn d1 (by norm_num) cp (by positivity) (1/2) 1 (by norm_num) one_pos limit limpos
  have lr : 0<(l:ℝ) := by exact_mod_cast lp
  have fr : 0<(f:ℝ) := by exact_mod_cast fp
  have zr : 0<(z:ℝ) := by exact_mod_cast zp
  obtain ⟨fine,two⟩ := lt_min_iff.mp lfine
  obtain ⟨massFine,countFine⟩ := lt_min_iff.mp two
  have rationalFine : l≤f/(16*(Δ:ℚ)) := by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa [D] using countFine.le
  let rounds := ⌈Λ/(l:ℝ)⌉₊
  obtain ⟨hlo,hhi⟩ := KMeansAccuracy.discrete_horizon Λ l Λn lr l1
  have f1 : f≤1 := by exact_mod_cast fmax.le
  have z1 : z≤1/2 := by
    apply (Rat.cast_le (K:=ℝ)).mp; norm_num; exact zmax.le
  have tau (r:ℕ) := taper_at ((r:ℝ)*(l:ℝ)) (z:ℝ) (by positivity) zr
  let τ := fun r => (tau r).choose
  have valid r := (tau r).choose_spec
  let make := fun r => setup_clock Δ dp f l (τ r) fp f1 lp rationalFine ⟨(valid r).1,(valid r).2.1⟩
  let clocks := fun r => (make r).choose
  have specs r := (make r).choose_spec
  have sm : (13+1/g)*D^2*(2*(l:ℝ))+(62+η)*(l:ℝ) ≤ guard := by
    have hsmall := (lt_div_iff₀ md).mp massFine
    dsimp only [denom] at hsmall
    linarith only [hsmall,mul_le_mul_of_nonneg_right e1 lr.le]
  have base : H*(4*g)+25*D*Real.exp (-Λ/2)≤h/4 := by simpa [H,Λ,g,D,Δ,div_eq_mul_inv] using initialLoss
  have eCost : H*(64*D^2*(l:ℝ))+H*(650*D^4*((f:ℝ)+l))*D ≤ C*H*((f:ℝ)+l)*D := by
    have factor : (l:ℝ) ≤ ((f:ℝ)+l)*D :=
      (le_add_of_nonneg_left fr.le).trans (le_mul_of_one_le_right (by positivity) d1)
    have hh := mul_le_mul_of_nonneg_left factor (show 0≤H*(64*D^2) by positivity)
    dsimp only [C]; linarith only [hh]
  have vError : H*valueRate Δ g z η l+H*radiusRate Δ f l*D+25*D*Real.exp (-Λ/2)≤h := by
    change H*153*(z:ℝ)+C*H*((f:ℝ)+l)*D≤h/2 at extra
    change H*(4*g+153*(z:ℝ)+η+64*D^2*(l:ℝ))+H*(650*D^4*((f:ℝ)+l))*D+25*D*Real.exp (-Λ/2)≤h
    calc
      _ = (H*(4*g)+25*D*Real.exp (-Λ/2)) + H*η +
          (H*153*(z:ℝ)+(H*(64*D^2*(l:ℝ))+H*(650*D^4*((f:ℝ)+l))*D)) := by ring
      _ ≤ h/4 + h/4 + (H*153*(z:ℝ)+C*H*((f:ℝ)+l)*D) :=
        add_le_add (add_le_add base et) (add_le_add_right eCost _)
      _ ≤ h/4+h/4+h/2 := add_le_add_right extra _
      _ = h := by ring
  have rr : 0≤radiusRate Δ f l := by dsimp [radiusRate]; positivity
  have vv : 0≤valueRate Δ g z η l := by dsimp [valueRate]; positivity
  have fl : H*radiusRate Δ f l+25*Real.exp (-Λ/2)≤h := by
    have bigger := le_mul_of_one_le_right (mul_nonneg H0.le rr) d1
    have expb := mul_le_mul_of_nonneg_right d1 (show 0≤25*Real.exp (-Λ/2) by positivity)
    apply le_trans _ vError
    apply add_le_add
    · exact bigger.trans (le_add_of_nonneg_left (mul_nonneg H0.le vv))
    · calc
        _ = 1*(25*Real.exp (-Λ/2)) := by ring
        _ ≤ _ := expb
        _ = _ := by ring
  refine ⟨s,large,⟨⟨rounds,l,f,z,η,Λ,clocks,lp,by exact_mod_cast l1,fp,zp,z1,ep,
    ⟨Λn,hlo,hhi⟩,fun r => (specs r).2.1,fun r => (specs r).2.2.1,
    fun r => (specs r).2.2.2.1,fun r => (specs r).2.2.2.2,?_,fine,sm,vError,fl⟩⟩⟩
  intro r
  change |(((make r).choose.τ:ℚ):ℝ)-_|≤_
  rw [(specs r).1]
  exact (valid r).2.2

#print axioms schedule_exists
end
end KMeansPhysicalCopies
