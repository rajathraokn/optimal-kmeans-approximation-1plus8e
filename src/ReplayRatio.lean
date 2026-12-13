import ReplayMult

/-! # Ratio clamp and the multiplier enclosures used by the program -/
namespace KReplay
open KMeansIntegerReplay

noncomputable section
attribute [local irreducible] K Q QQ KQ KK KQKK K2 K12

theorem natdiv_le (x y : ℕ) : ((x / y : ℕ) : ℝ) ≤ (x:ℝ) / y := Nat.cast_div_le

/-- The lower end of `ratio` as a real number, with its two defining properties. -/
theorem ratio_lo_bound (A W : NI) (U Wr : ℝ) (hA : mem A U) (hW : mem W Wr) (hU : 0 ≤ U) (hWp : 0 < Wr)
    (v : ℕ) (hv : v = if Nat.ble W.H K = true then 11 * Q
        else if Nat.ble (11 * W.H + A.L) K12 = true then 11 * Q
        else if Nat.ble K A.L = true then 0 else (K - A.L) * Q / (W.H - K)) :
    (v:ℝ) ≤ min 11 (U / Wr) * Q ∧ (v:ℝ) ≤ 11 * Q := by
  have hq := Q_pos
  have hA' := hA; have hW' := hW
  unfold mem at hA' hW'; rw [lo_real, hi_real] at hA' hW'
  have q11 : ((11 * Q : ℕ):ℝ) = 11 * Q := by push_cast; ring
  subst hv
  split_ifs with c1 c2 c3
  · simp only [Nat.ble_eq] at c1
    have : (W.H:ℝ) ≤ K := by exact_mod_cast c1
    nlinarith [hW'.2]
  · simp only [Nat.ble_eq, not_le] at c1 c2
    have c2r : (11:ℝ) * W.H + A.L ≤ 12 * K := by
      have : ((11 * W.H + A.L : ℕ):ℝ) ≤ ((12 * K : ℕ):ℝ) := by rw [K12_eq] at c2; exact_mod_cast c2
      push_cast at this; linarith
    have hhi : (K:ℝ) < W.H := by exact_mod_cast c1
    have h11 : 11 ≤ U / Wr := by
      rw [le_div_iff₀ hWp]
      have : 11 * (Wr * Q) ≤ U * Q := by nlinarith [hW'.2, hA'.1]
      nlinarith
    rw [min_eq_left h11, q11]; exact ⟨le_rfl, le_rfl⟩
  · push_cast
    constructor
    · exact mul_nonneg (le_min (by norm_num) (div_nonneg hU hWp.le)) hq.le
    · positivity
  · simp only [Nat.ble_eq, not_le] at c1 c2 c3
    have l1 : (A.L:ℝ) < K := by exact_mod_cast c3
    have l2 : (K:ℝ) < W.H := by exact_mod_cast c1
    have hlo : (0:ℝ) < (K:ℝ) - A.L := by linarith
    have hhi : (0:ℝ) < (W.H:ℝ) - K := by linarith
    have c2r : (12:ℝ) * K < 11 * W.H + A.L := by
      have : ((12 * K : ℕ):ℝ) < ((11 * W.H + A.L : ℕ):ℝ) := by rw [K12_eq] at c2; exact_mod_cast c2
      push_cast at this; linarith
    have d := natdiv_le ((K - A.L) * Q) (W.H - K)
    rw [Nat.cast_mul, Nat.cast_sub c3.le, Nat.cast_sub c1.le] at d
    have k1 : ((K:ℝ) - A.L) * Q / ((W.H:ℝ) - K) ≤ U / Wr * Q := by
      rw [div_le_iff₀ hhi, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hWp]
      have := mul_le_mul hA'.1 hW'.2 (by nlinarith) (by nlinarith [hA'.1])
      nlinarith
    have k2 : ((K:ℝ) - A.L) * Q / ((W.H:ℝ) - K) ≤ 11 * Q := by
      rw [div_le_iff₀ hhi]; nlinarith
    have k3 : ((K:ℝ) - A.L) * Q / ((W.H:ℝ) - K) ≤ min 11 (U / Wr) * Q := by
      rcases min_cases (11:ℝ) (U / Wr) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    exact ⟨d.trans k3, d.trans k2⟩

theorem ratio_mem (A W : NI) (U Wr : ℝ) (hA : mem A U) (hW : mem W Wr) (hU : 0 ≤ U) (hWp : 0 < Wr) :
    mem (ratio A W) (min 11 (U / Wr)) := by
  have hq := Q_pos
  have hA' := hA; have hW' := hW
  unfold mem at hA' hW'; rw [lo_real, hi_real] at hA' hW'
  have q11 : ((11 * Q : ℕ):ℝ) = 11 * Q := by push_cast; ring
  unfold ratio
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, ndiv]
  obtain ⟨lb, l11⟩ := ratio_lo_bound A W U Wr hA hW hU hWp _ rfl
  apply ofNat_mem
  · have : (11:ℝ) * Q ≤ K := by
      have : 11 * Q ≤ K := by norm_num [Q, K]
      exact_mod_cast this
    exact_mod_cast l11.trans this
  refine ⟨lb, ?_⟩
  split_ifs with c1 c2
  · rw [q11]; nlinarith [min_le_left (11:ℝ) (U / Wr)]
  · rw [q11]; nlinarith [min_le_left (11:ℝ) (U / Wr)]
  · simp only [Nat.ble_eq, not_le] at c1 c2
    have l1 : (W.L:ℝ) < K := by exact_mod_cast c1
    have hlo : (0:ℝ) < (K:ℝ) - W.L := by linarith
    have AH : K ≤ A.H := by
      have : (K:ℝ) ≤ A.H := by nlinarith [hA'.2]
      exact_mod_cast this
    have Dpos : 0 < K - W.L := Nat.sub_pos_of_lt c1
    have ceil : (A.H - K) * Q ≤ ((A.H - K) * Q + (K - W.L) - 1) / (K - W.L) * (K - W.L) := by
      have d := Nat.lt_div_mul_add (a := (A.H - K) * Q + (K - W.L) - 1) Dpos
      generalize ((A.H - K) * Q + (K - W.L) - 1) / (K - W.L) * (K - W.L) = M at d ⊢
      generalize (A.H - K) * Q = P at d ⊢
      generalize K - W.L = D at d Dpos ⊢
      omega
    have cr : ((A.H:ℝ) - K) * Q ≤
        ((((A.H - K) * Q + (K - W.L) - 1) / (K - W.L) : ℕ):ℝ) * ((K:ℝ) - W.L) := by
      have : (((A.H - K) * Q : ℕ):ℝ) ≤
          ((((A.H - K) * Q + (K - W.L) - 1) / (K - W.L) : ℕ):ℝ) * ((K - W.L : ℕ):ℝ) := by
        exact_mod_cast ceil
      rw [Nat.cast_mul, Nat.cast_sub AH, Nat.cast_sub c1.le] at this
      exact this
    set c := ((((A.H - K) * Q + (K - W.L) - 1) / (K - W.L) : ℕ):ℝ)
    have key : U / Wr * Q ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hWp]
      have h1 : U * Q * ((K:ℝ) - W.L) ≤ ((A.H:ℝ) - K) * (Wr * Q) := by
        have := mul_le_mul hA'.2 hW'.1 hlo.le (by nlinarith [hA'.2])
        nlinarith
      have h2 : (U * Q) * ((K:ℝ) - W.L) ≤ (c * Wr) * ((K:ℝ) - W.L) := by nlinarith
      exact le_of_mul_le_mul_right h2 hlo
    have : min 11 (U / Wr) * Q ≤ U / Wr * Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le
    linarith

theorem multI_mem (e : Bool) (A W : NI) (U Wr : ℝ) (hA : mem A U) (hW : mem W Wr) (hU : 0 ≤ U)
    (hWp : 0 < Wr) : mem (multI e A W) (KMeansFrozen.multiplier e (U / Wr)) := by
  have r := ratio_mem A W U Wr hA hW hU hWp
  have v := (multVS_value e A W _ r (le_min (by norm_num) (div_nonneg hU hWp.le))).1
  have c := clamped_multiplier e (U / Wr) (div_nonneg hU hWp.le)
  rw [max_eq_right (div_nonneg hU hWp.le)] at c
  unfold multI; rw [← c]; exact v

/-- A slope member for the unclamped ratio: `min 11` is monotone and 1-Lipschitz, and
whenever it clamps the tail slope `0` is in the hull. -/
theorem slope_unclamped (e : Bool) (A W : NI) (ρp ρc : ℝ) (p0 : 0 ≤ ρp) (c0 : 0 ≤ ρc)
    (hp : mem (ratio A W) (min 11 ρp)) (hc : mem (ratio A W) (min 11 ρc)) :
    ∃ k, mem (multVS e A W).2 k ∧
      KMeansFrozen.multiplier e ρp - KMeansFrozen.multiplier e ρc = k * (ρp - ρc) := by
  have hq := Q_pos
  obtain ⟨k, hk, eq⟩ := multVS_slope e A W _ _ hp hc (le_min (by norm_num) p0) (le_min (by norm_num) c0)
  have cp := clamped_multiplier e ρp p0
  have cc := clamped_multiplier e ρc c0
  rw [max_eq_right p0] at cp; rw [max_eq_right c0] at cc
  rw [cp, cc] at eq
  by_cases both : ρp ≤ 11 ∧ ρc ≤ 11
  · rw [min_eq_right both.1, min_eq_right both.2] at eq
    exact ⟨k, hk, eq⟩
  -- one of them is clamped: the tail is reachable and 0 is in the slope hull
  have zero_in : mem (multVS e A W).2 0 := by
    have hi11 : (10:ℝ) * Q ≤ hi (ratio A W) := by
      rcases not_and_or.mp both with h | h
      · have := hp.2; rw [min_eq_left (le_of_lt (lt_of_not_ge h))] at this; nlinarith
      · have := hc.2; rw [min_eq_left (le_of_lt (lt_of_not_ge h))] at this; nlinarith
    rw [multVS_eq, startAcc_tail e _ hi11]
    exact incl_mem (walk_incl e _ knots _).2 zero_mem
  by_cases same : ρp = ρc
  · exact ⟨0, zero_in, by rw [same]; ring⟩
  have dne : ρp - ρc ≠ 0 := sub_ne_zero.mpr same
  set lam := (min 11 ρp - min 11 ρc) / (ρp - ρc)
  have lam0 : 0 ≤ lam := by
    rcases lt_or_gt_of_ne same with h | h
    · apply div_nonneg_of_nonpos
      · have := min_le_min_left 11 h.le; linarith
      · linarith
    · apply div_nonneg
      · have := min_le_min_left 11 h.le; linarith
      · linarith
  have lam1 : lam ≤ 1 := by
    rcases lt_or_gt_of_ne same with h | h
    · rw [div_le_one_of_neg (by linarith)]
      rcases min_cases 11 ρp with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases min_cases 11 ρc with ⟨b, _⟩ | ⟨b, _⟩ <;>
        rw [a, b] <;> linarith
    · rw [div_le_one (by linarith)]
      rcases min_cases 11 ρp with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases min_cases 11 ρc with ⟨b, _⟩ | ⟨b, _⟩ <;>
        rw [a, b] <;> linarith
  refine ⟨k * lam, ?_, ?_⟩
  · rcases le_total 0 k with k0 | k0
    · exact mem_between zero_in hk (mul_nonneg k0 lam0) (by nlinarith)
    · exact mem_between hk zero_in (by nlinarith) (mul_nonpos_iff.mpr (Or.inr ⟨k0, lam0⟩))
  · rw [eq, mul_assoc]; congr 1; exact (div_mul_cancel₀ _ dne).symm

theorem inv_lo_nonneg (W : NI) : (0:ℝ) ≤ lo W.inv := by
  rw [lo_real]; simp only [NI.inv]
  have hle : Nat.sub K (Nat.div QQ (Nat.sub W.H K)) ≤ K := Nat.sub_le _ _
  have : ((Nat.sub K (Nat.div QQ (Nat.sub W.H K)) : ℕ):ℝ) ≤ K := by exact_mod_cast hle
  linarith

theorem multJ_unfold (e : Bool) (A B W : NI) (n : Bool) :
    multJ e A B W n =
      if (Nat.beq (multVS e A W).2.L K && Nat.beq (multVS e A W).2.H K) = true then J.lift (multVS e A W).1
      else if n = true then
        ⟨(multVS e A W).1, zero, zero, ((multVS e A W).2.mul W.inv.sq).mul (one.sub B),
          ((multVS e A W).2.mul W.inv.sq).mul A⟩
      else
        ⟨(multVS e A W).1, zero, zero, ((multVS e A W).2.mul W.inv.sq).mul A,
          ((multVS e A W).2.mul W.inv.sq).mul (one.sub B)⟩ := rfl

/-- The multiplier jet: value hull and secant coefficients through the ratio. -/
theorem multJ_jh (e : Bool) (A B Wv : NI) (n : Bool) (h : Fin 4 → ℝ) (Ap Ac Bp Bc : ℝ)
    (hAp : mem A Ap) (hAc : mem A Ac) (_hBp : mem B Bp) (hBc : mem B Bc)
    (hWp : mem Wv (1 - Ap - Bp)) (hWc : mem Wv (1 - Ac - Bc)) (hl : Wv.lpos = true)
    (Ap0 : 0 ≤ Ap) (Ac0 : 0 ≤ Ac)
    (hh : (n = true ∧ h 2 = Ap - Ac ∧ h 3 = Bp - Bc) ∨ (n = false ∧ h 3 = Ap - Ac ∧ h 2 = Bp - Bc)) :
    JH h (multJ e A B Wv n) (KMeansFrozen.multiplier e (Ap / (1 - Ap - Bp)))
      (KMeansFrozen.multiplier e (Ac / (1 - Ac - Bc))) := by
  have hq := Q_pos
  have wpos (w : ℝ) (hw : mem Wv w) : 0 < w := by
    unfold mem at hw; rw [lo_real] at hw
    simp only [NI.lpos, Nat.blt_eq] at hl
    have : (Wv.L:ℝ) < K := by exact_mod_cast hl
    nlinarith [hw.1]
  have Wp0 := wpos _ hWp
  have Wc0 := wpos _ hWc
  have p0 : 0 ≤ Ap / (1 - Ap - Bp) := div_nonneg Ap0 Wp0.le
  have c0 : 0 ≤ Ac / (1 - Ac - Bc) := div_nonneg Ac0 Wc0.le
  have rp := ratio_mem A Wv Ap _ hAp hWp Ap0 Wp0
  have rc := ratio_mem A Wv Ac _ hAc hWc Ac0 Wc0
  have vp := (multVS_value e A Wv _ rp (le_min (by norm_num) p0)).1
  have vc := (multVS_value e A Wv _ rc (le_min (by norm_num) c0)).1
  have cp := clamped_multiplier e _ p0
  have cc := clamped_multiplier e _ c0
  rw [max_eq_right p0] at cp; rw [max_eq_right c0] at cc
  rw [cp] at vp; rw [cc] at vc
  obtain ⟨k, hk, heq⟩ := slope_unclamped e A Wv _ _ p0 c0 rp rc
  rw [multJ_unfold]
  split_ifs with hz hn
  · -- zero slope hull: the multiplier is constant between the two points
    simp only [Bool.and_eq_true, Nat.beq_eq] at hz
    have k0 : k = 0 := by
      unfold mem at hk; rw [lo_real, hi_real, hz.1, hz.2] at hk
      simp only [sub_self] at hk
      have := hk.1; have := hk.2; nlinarith
    rw [k0, zero_mul, sub_eq_zero] at heq
    rw [heq] at vp ⊢
    exact lift_jh vc
  all_goals
    have D := sq_mem_mul (inv_mem hWp hl) (inv_mem hWc hl) (inv_lo_nonneg Wv)
    have df := mul_mem hk D
    have dA := mul_mem df (sub_mem one_mem hBc)
    have dB := mul_mem df hAc
    have id : Ap / (1 - Ap - Bp) - Ac / (1 - Ac - Bc) =
        (1 / (1 - Ap - Bp) * (1 / (1 - Ac - Bc))) * ((1 - Bc) * (Ap - Ac) + Ac * (Bp - Bc)) := by
      field_simp; ring
  · obtain ⟨_, h2, h3⟩ | ⟨hf, _, _⟩ := hh
    · refine ⟨vp, vc, 0, 0, _, _, zero_mem, zero_mem, dA, dB, ?_⟩
      rw [heq, id, h2, h3]; ring
    · exact absurd hf (by simpa using! hn)
  · obtain ⟨ht, _, _⟩ | ⟨_, h3, h2⟩ := hh
    · exact absurd ht hn
    · refine ⟨vp, vc, 0, 0, _, _, zero_mem, zero_mem, dB, dA, ?_⟩
      rw [heq, id, h2, h3]; ring

end
end KReplay
