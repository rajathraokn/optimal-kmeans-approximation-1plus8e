import ReplayArith

/-! # Squares, reciprocals, exact division and finite-difference jets -/
namespace KReplay

noncomputable section
attribute [local irreducible] K Q QQ KQ KK KQKK K2 K12

theorem sqNL_ge (L : ℕ) : (K:ℝ) * Q - ((K:ℝ) - L)^2 ≤ (sqNL L : ℝ) := by
  simp only [sqNL, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _); push_cast; exact le_of_eq (by ring)
theorem sqPL_ge (L : ℕ) : (K:ℝ) * Q + ((K:ℝ) - L)^2 ≤ (sqPL L : ℝ) := by
  simp only [sqPL, KQKK, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _); push_cast; exact le_of_eq (by ring)
theorem sqNH_ge (H : ℕ) : (K:ℝ) * Q - ((H:ℝ) - K)^2 ≤ (sqNH H : ℝ) := by
  simp only [sqNH, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _); push_cast; exact le_of_eq (by ring)
theorem sqPH_ge (H : ℕ) : (K:ℝ) * Q + ((H:ℝ) - K)^2 ≤ (sqPH H : ℝ) := by
  simp only [sqPH, KQKK, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _); push_cast; exact le_of_eq (by ring)

theorem sq_mem {a : NI} {x : ℝ} (ha : mem a x) : mem a.sq (x*x) := by
  have hq := Q_pos
  have ha' := ha
  unfold mem at ha; rw [lo_real, hi_real] at ha
  unfold NI.sq
  split_ifs with h1 h2
  · simp only [Nat.blt_eq] at h1
    have hk : (a.H:ℝ) < K := by exact_mod_cast h1
    have u : x * Q ≤ (a.H:ℝ) - K := ha.2
    have l : (K:ℝ) - a.L ≤ x * Q := ha.1
    constructor
    · have := lower_of (sqNH a.H) (x*x) (((a.H:ℝ) - K)^2) (by linarith [sqNH_ge a.H]) (by nlinarith)
      simpa [lo] using! this
    · have := upper_of (sqPL a.L) (x*x) (((K:ℝ) - a.L)^2) (by linarith [sqPL_ge a.L]) (by nlinarith)
      simpa [hi] using! this
  · simp only [Nat.blt_eq, not_lt] at h1 h2
    have hk : (K:ℝ) ≤ a.H := by exact_mod_cast h1
    have hk2 : (K:ℝ) < a.L := by exact_mod_cast h2
    have M1 : (a.L:ℝ) ≤ (nmax a.L a.H : ℕ) := by rw [nmax_eq]; exact_mod_cast le_max_left _ _
    have M2 : (a.H:ℝ) ≤ (nmax a.L a.H : ℕ) := by rw [nmax_eq]; exact_mod_cast le_max_right _ _
    constructor
    · rw [lo_real]; simp only [sub_self]; nlinarith [mul_self_nonneg x]
    · have := upper_of (sqPH (nmax a.L a.H)) (x*x) ((((nmax a.L a.H : ℕ):ℝ) - K)^2)
        (by linarith [sqPH_ge (nmax a.L a.H)]) (by nlinarith [ha.1, ha.2])
      simpa [hi] using! this
  · simp only [Nat.blt_eq, not_lt] at h1 h2
    have hk2 : (a.L:ℝ) ≤ K := by exact_mod_cast h2
    constructor
    · have := lower_of (sqNL a.L) (x*x) (((K:ℝ) - a.L)^2) (by linarith [sqNL_ge a.L]) (by nlinarith [ha.1])
      simpa [lo] using! this
    · have := upper_of (sqPH a.H) (x*x) (((a.H:ℝ) - K)^2) (by linarith [sqPH_ge a.H])
        (by nlinarith [ha.1, ha.2])
      simpa [hi] using! this

/-- Products of two members of a nonnegative interval lie in its square. -/
theorem sq_mem_mul {a : NI} {u w : ℝ} (hu : mem a u) (hw : mem a w) (h0 : (0:ℝ) ≤ lo a) :
    mem a.sq (u*w) := by
  have hq := Q_pos
  unfold mem at hu hw
  rw [lo_real, hi_real] at hu hw
  rw [lo_real] at h0
  have hLr : (a.L:ℝ) ≤ K := by linarith
  have hL : a.L ≤ K := by exact_mod_cast hLr
  have h1 : ¬ a.H < K := by
    intro h; have : (a.H:ℝ) < K := by exact_mod_cast h
    linarith [hu.1, hu.2]
  unfold NI.sq
  rw [blt_false h1, blt_false (not_lt.mpr hL)]
  simp only [Bool.false_eq_true, ite_false]
  constructor
  · have := lower_of (sqNL a.L) (u*w) (((K:ℝ) - a.L)^2) (by linarith [sqNL_ge a.L])
      (by nlinarith [mul_le_mul hu.1 hw.1 h0 (h0.trans hu.1)])
    simpa [lo] using! this
  · have := upper_of (sqPH a.H) (u*w) (((a.H:ℝ) - K)^2) (by linarith [sqPH_ge a.H])
      (by nlinarith [mul_le_mul hu.2 hw.2 (h0.trans hw.1) (h0.trans (hu.1.trans hu.2))])
    simpa [hi] using! this

theorem inv_mem {a : NI} {x : ℝ} (ha : mem a x) (hp : a.lpos = true) : mem a.inv (1/x) := by
  have hq := Q_pos
  unfold mem at ha; rw [lo_real, hi_real] at ha
  simp only [NI.lpos, Nat.blt_eq] at hp
  have hLr : (a.L:ℝ) < K := by exact_mod_cast hp
  have xpos : 0 < x * Q := by linarith [ha.1]
  have x0 : 0 < x := by nlinarith
  have hHr : (K:ℝ) < a.H := by linarith [ha.1, ha.2]
  have hH : K < a.H := by exact_mod_cast hHr
  have lr : ((K - a.L : ℕ):ℝ) = K - a.L := by rw [Nat.cast_sub hp.le]
  have hr : ((a.H - K : ℕ):ℝ) = a.H - K := by rw [Nat.cast_sub hH.le]
  have l0 : 0 < K - a.L := Nat.sub_pos_of_lt hp
  have h0 : 0 < a.H - K := Nat.sub_pos_of_lt hH
  have qq : ((QQ:ℕ):ℝ) = (Q:ℝ) * Q := by rw [QQ_eq]; push_cast; ring
  unfold mem; rw [lo_real, hi_real]
  simp only [NI.inv, Nat.add_eq, Nat.sub_eq, ndiv]
  constructor
  · have d1 : ((QQ / (a.H - K) : ℕ):ℝ) * ((a.H - K : ℕ):ℝ) ≤ (QQ:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self QQ (a.H - K)
    have s1 := natsub K (QQ / (a.H - K))
    rw [qq, hr] at d1
    have key : ((QQ / (a.H - K) : ℕ):ℝ) ≤ 1 / x * Q := by
      have c0 : (0:ℝ) ≤ ((QQ / (a.H - K) : ℕ):ℝ) := Nat.cast_nonneg _
      have : ((QQ / (a.H - K) : ℕ):ℝ) * (x * Q) ≤ Q * Q :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [ha.2]) c0) d1
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ x0]
      nlinarith
    linarith
  · have d3 : QQ ≤ (QQ + (K - a.L) - 1) / (K - a.L) * (K - a.L) := by
      have d2 := Nat.lt_div_mul_add (a := QQ + (K - a.L) - 1) l0
      generalize (QQ + (K - a.L) - 1) / (K - a.L) * (K - a.L) = M at d2 ⊢
      generalize K - a.L = l at d2 l0 ⊢
      omega
    have d3r : ((QQ:ℕ):ℝ) ≤ (((QQ + (K - a.L) - 1) / (K - a.L) : ℕ):ℝ) * ((K - a.L : ℕ):ℝ) := by
      exact_mod_cast d3
    rw [qq, lr] at d3r
    set c := (((QQ + (K - a.L) - 1) / (K - a.L) : ℕ):ℝ)
    have c0 : 0 ≤ c := Nat.cast_nonneg _
    have key : 1 / x * Q ≤ c := by
      have h2 : c * ((K:ℝ) - a.L) ≤ c * (x * Q) := mul_le_mul_of_nonneg_left ha.1 c0
      have h3 : (Q:ℝ) * Q ≤ (c * x) * Q := by linarith
      have h4 : (Q:ℝ) ≤ c * x := le_of_mul_le_mul_right h3 hq
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ x0]; linarith
    push_cast; linarith

theorem divint_mem {a : NI} {x : ℝ} (ha : mem a x) (n : ℕ) (hn : 1 ≤ n) :
    mem (a.divint n) (x / n) := by
  have hq := Q_pos
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  unfold mem at ha ⊢; rw [lo_real, hi_real] at ha ⊢
  simp only [NI.divint, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, ndiv]
  have npos : 0 < n := hn
  have KP : K ≤ n * K := Nat.le_mul_of_pos_left K npos
  -- integer form of the ceiling bound: n * floor(N/n) ≥ N + 1 - n
  have ceilb (y : ℕ) : n * K + y - K ≤ (n * K + y + (n - 1) - K) / n * n := by
    have d := Nat.lt_div_mul_add (a := n * K + y + (n - 1) - K) npos
    generalize (n * K + y + (n - 1) - K) / n * n = M at d ⊢
    generalize n * K = P at d KP ⊢
    omega
  have Pr : ((n * K : ℕ):ℝ) = (n:ℝ) * K := by push_cast; ring
  constructor
  · have c := ceilb a.L
    have cr : ((n * K + a.L - K : ℕ):ℝ) ≤ (((n * K + a.L + (n - 1) - K) / n : ℕ):ℝ) * n := by
      exact_mod_cast c
    rw [Nat.cast_sub (le_add_right KP)] at cr
    push_cast at cr
    rw [div_mul_eq_mul_div, le_div_iff₀ n0]
    nlinarith [ha.1]
  · have c := ceilb a.H
    have cr : ((n * K + a.H - K : ℕ):ℝ) ≤ (((n * K + a.H + (n - 1) - K) / n : ℕ):ℝ) * n := by
      exact_mod_cast c
    rw [Nat.cast_sub (le_add_right KP)] at cr
    push_cast at cr
    rw [div_mul_eq_mul_div, div_le_iff₀ n0]
    nlinarith [ha.2]

/-! ## Jets -/

/-- A jet encloses the values at `p` and `c` and finite-difference coefficients
`g` with `x - c = Σ g_i h_i`, where `h = p - c`. -/
def JH (h : Fin 4 → ℝ) (j : J) (x c : ℝ) : Prop :=
  mem j.v x ∧ mem j.v c ∧ ∃ g0 g1 g2 g3 : ℝ, mem j.d0 g0 ∧ mem j.d1 g1 ∧ mem j.d2 g2 ∧ mem j.d3 g3 ∧
    x - c = g0 * h 0 + g1 * h 1 + g2 * h 2 + g3 * h 3

variable {h : Fin 4 → ℝ}

theorem lift_jh {a : NI} {x : ℝ} (ha : mem a x) : JH h (J.lift a) x x :=
  ⟨ha, ha, 0, 0, 0, 0, zero_mem, zero_mem, zero_mem, zero_mem, by ring⟩

theorem add_jh {a b : J} {x c y d : ℝ} (ha : JH h a x c) (hb : JH h b y d) :
    JH h (a.add b) (x+y) (c+d) := by
  obtain ⟨a1, a2, g0, g1, g2, g3, m0, m1, m2, m3, e⟩ := ha
  obtain ⟨b1, b2, f0, f1, f2, f3, n0, n1, n2, n3, e'⟩ := hb
  exact ⟨add_mem a1 b1, add_mem a2 b2, g0+f0, g1+f1, g2+f2, g3+f3, add_mem m0 n0, add_mem m1 n1,
    add_mem m2 n2, add_mem m3 n3, by linear_combination e + e'⟩

theorem sub_jh {a b : J} {x c y d : ℝ} (ha : JH h a x c) (hb : JH h b y d) :
    JH h (a.sub b) (x-y) (c-d) := by
  obtain ⟨a1, a2, g0, g1, g2, g3, m0, m1, m2, m3, e⟩ := ha
  obtain ⟨b1, b2, f0, f1, f2, f3, n0, n1, n2, n3, e'⟩ := hb
  exact ⟨sub_mem a1 b1, sub_mem a2 b2, g0-f0, g1-f1, g2-f2, g3-f3, sub_mem m0 n0, sub_mem m1 n1,
    sub_mem m2 n2, sub_mem m3 n3, by linear_combination e - e'⟩

theorem mul_jh {a b : J} {x c y d : ℝ} (ha : JH h a x c) (hb : JH h b y d) :
    JH h (a.mul b) (x*y) (c*d) := by
  obtain ⟨a1, a2, g0, g1, g2, g3, m0, m1, m2, m3, e⟩ := ha
  obtain ⟨b1, b2, f0, f1, f2, f3, n0, n1, n2, n3, e'⟩ := hb
  refine ⟨mul_mem a1 b1, mul_mem a2 b2, g0*d + x*f0, g1*d + x*f1, g2*d + x*f2, g3*d + x*f3,
    add_mem (mul_mem m0 b2) (mul_mem a1 n0), add_mem (mul_mem m1 b2) (mul_mem a1 n1),
    add_mem (mul_mem m2 b2) (mul_mem a1 n2), add_mem (mul_mem m3 b2) (mul_mem a1 n3), ?_⟩
  have : x*y - c*d = (x - c) * d + x * (y - d) := by ring
  rw [this, e, e']; ring

theorem sq_jh {a : J} {x c : ℝ} (ha : JH h a x c) : JH h a.sq (x*x) (c*c) := by
  obtain ⟨a1, a2, g0, g1, g2, g3, m0, m1, m2, m3, e⟩ := ha
  have t := add_mem a1 a2
  refine ⟨sq_mem a1, sq_mem a2, (x+c)*g0, (x+c)*g1, (x+c)*g2, (x+c)*g3,
    mul_mem t m0, mul_mem t m1, mul_mem t m2, mul_mem t m3, ?_⟩
  have : x*x - c*c = (x + c) * (x - c) := by ring
  rw [this, e]; ring

theorem inv_jh {a : J} {x c : ℝ} (ha : JH h a x c) (hp : a.v.lpos = true) :
    JH h a.inv (1/x) (1/c) := by
  obtain ⟨a1, a2, g0, g1, g2, g3, m0, m1, m2, m3, e⟩ := ha
  have hq := Q_pos
  have r1 := inv_mem a1 hp
  have r2 := inv_mem a2 hp
  have pos (z : ℝ) (hz : mem a.v z) : 0 < z := by
    unfold mem at hz; rw [lo_real] at hz
    simp only [NI.lpos, Nat.blt_eq] at hp
    have : (a.v.L:ℝ) < K := by exact_mod_cast hp
    nlinarith [hz.1]
  have x0 := pos x a1
  have c0 := pos c a2
  have r0 : (0:ℝ) ≤ lo a.v.inv := by
    rw [lo_real]; simp only [NI.inv]
    have hle : Nat.sub K (Nat.div QQ (Nat.sub a.v.H K)) ≤ K := Nat.sub_le _ _
    have : ((Nat.sub K (Nat.div QQ (Nat.sub a.v.H K)) : ℕ):ℝ) ≤ K := by exact_mod_cast hle
    linarith
  have s := neg_mem (sq_mem_mul r1 r2 r0)
  refine ⟨r1, r2, -(1/x*(1/c))*g0, -(1/x*(1/c))*g1, -(1/x*(1/c))*g2, -(1/x*(1/c))*g3,
    mul_mem s m0, mul_mem s m1, mul_mem s m2, mul_mem s m3, ?_⟩
  have : 1/x - 1/c = -(1/x*(1/c)) * (x - c) := by field_simp; ring
  rw [this, e]; ring

theorem hz_mem {d : NI} {g k : ℝ} (hd : mem d g) (k0 : 0 ≤ k) (k1 : k ≤ 1) : mem (hz d) (k*g) := by
  unfold hz NI.hull mem at *
  rw [lo_real, hi_real] at *
  simp only [zero, nmax_eq]
  have hq := Q_pos
  have A : (d.L:ℝ) ≤ (max K d.L : ℕ) := by exact_mod_cast le_max_right _ _
  have B : (K:ℝ) ≤ (max K d.L : ℕ) := by exact_mod_cast le_max_left _ _
  have C : (d.H:ℝ) ≤ (max K d.H : ℕ) := by exact_mod_cast le_max_right _ _
  have D : (K:ℝ) ≤ (max K d.H : ℕ) := by exact_mod_cast le_max_left _ _
  constructor
  · rcases le_total 0 g with g0 | g0
    · nlinarith [mul_nonneg k0 g0]
    · nlinarith [mul_le_mul_of_nonneg_left hd.1 k0]
  · rcases le_total 0 g with g0 | g0
    · nlinarith [mul_le_mul_of_nonneg_left hd.2 k0]
    · nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨k0, g0⟩)]

theorem pos_jh {a : J} {x c : ℝ} (ha : JH h a x c) : JH h a.pos (max 0 x) (max 0 c) := by
  obtain ⟨a1, a2, g0, g1, g2, g3, m0, m1, m2, m3, e⟩ := ha
  have hq := Q_pos
  unfold J.pos
  split_ifs with h1 h2
  · -- both negative
    simp only [Nat.blt_eq] at h1
    have : (a.v.H:ℝ) < K := by exact_mod_cast h1
    have xn : x ≤ 0 := by unfold mem at a1; rw [hi_real] at a1; nlinarith [a1.2]
    have cn : c ≤ 0 := by unfold mem at a2; rw [hi_real] at a2; nlinarith [a2.2]
    have p := pos_mem a1
    rw [max_eq_left xn, max_eq_left cn] at *
    exact lift_jh p
  · -- both positive
    simp only [Nat.blt_eq] at h2
    have : (a.v.L:ℝ) < K := by exact_mod_cast h2
    have xp : 0 ≤ x := by unfold mem at a1; rw [lo_real] at a1; nlinarith [a1.1]
    have cp : 0 ≤ c := by unfold mem at a2; rw [lo_real] at a2; nlinarith [a2.1]
    have p1 := pos_mem a1; have p2 := pos_mem a2
    rw [max_eq_right xp] at p1 ⊢; rw [max_eq_right cp] at p2 ⊢
    exact ⟨p1, p2, g0, g1, g2, g3, m0, m1, m2, m3, e⟩
  · -- secant of the positive part
    obtain ⟨k, k0, k1, ek⟩ : ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ max 0 x - max 0 c = k * (x - c) := by
      rcases le_total x 0 with xn | xp <;> rcases le_total c 0 with cn | cp
      · exact ⟨0, le_rfl, by norm_num, by rw [max_eq_left xn, max_eq_left cn]; ring⟩
      · rcases eq_or_lt_of_le cp with ce | cp'
        · exact ⟨0, le_rfl, by norm_num, by rw [max_eq_left xn, ← ce]; simp⟩
        · refine ⟨c / (c - x), by apply div_nonneg cp; linarith, ?_, ?_⟩
          · rw [div_le_one (by linarith)]; linarith
          · rw [max_eq_left xn, max_eq_right cp]
            have hne : c - x ≠ 0 := by linarith
            rw [div_mul_eq_mul_div, eq_div_iff hne]; ring
      · rcases eq_or_lt_of_le xp with xe | xp'
        · exact ⟨0, le_rfl, by norm_num, by rw [max_eq_left cn, ← xe]; simp⟩
        · refine ⟨x / (x - c), by apply div_nonneg xp; linarith, ?_, ?_⟩
          · rw [div_le_one (by linarith)]; linarith
          · rw [max_eq_right xp, max_eq_left cn]
            have hne : x - c ≠ 0 := by linarith
            rw [div_mul_cancel₀ _ hne]; ring
      · exact ⟨1, by norm_num, le_rfl, by rw [max_eq_right xp, max_eq_right cp]; ring⟩
    refine ⟨pos_mem a1, pos_mem a2, k*g0, k*g1, k*g2, k*g3, hz_mem m0 k0 k1, hz_mem m1 k0 k1,
      hz_mem m2 k0 k1, hz_mem m3 k0 k1, ?_⟩
    rw [ek, e]; ring

end
end KReplay
