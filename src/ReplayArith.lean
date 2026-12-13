import RationalBox
import ReplayCore

/-! # Soundness of the encoded integer interval arithmetic

An encoded interval `a : NI` denotes the real interval `[(K-L)/Q, (H-K)/Q]`.
Every operation of `ReplayCore` encloses the corresponding real operation.
Truncated subtraction only widens results, so no range side conditions appear. -/
namespace KReplay

noncomputable section

def lo (a : NI) : ℤ := (K:ℤ) - a.L
def hi (a : NI) : ℤ := (a.H:ℤ) - K

/-- Real membership in an encoded interval (grid scale `Q`). -/
def mem (a : NI) (x : ℝ) : Prop := (lo a : ℝ) ≤ x * Q ∧ x * Q ≤ (hi a : ℝ)

theorem Q_pos : (0:ℝ) < Q := by norm_num [Q]
theorem K_eq : (K:ℕ) = 2^100 := by norm_num [K]
theorem Q_eq : (Q:ℕ) = 2^34 := by norm_num [Q]

theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem QQ_eq : QQ = Q * Q := rfl
theorem KQ_eq : KQ = K * Q := rfl
theorem KK_eq : KK = K * K := rfl
theorem KQKK_eq : KQKK = K * Q + K * K := rfl
theorem K2_eq : K2 = 2 * K := rfl
theorem K12_eq : K12 = 12 * K := rfl
theorem Q_le_K : Q ≤ K := by norm_num [Q, K]
theorem Q_pos_nat : 0 < Q := by norm_num [Q]

theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b
  · rfl
  · exact absurd (by simpa [Nat.blt_eq] using! e) h

theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases e : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true e) h

theorem lo_real (a : NI) : (lo a : ℝ) = (K:ℝ) - a.L := by simp [lo]
theorem hi_real (a : NI) : (hi a : ℝ) = (a.H:ℝ) - K := by simp [hi]

/-- Truncated subtraction is at least the real difference. -/
theorem natsub (a b : ℕ) : (a:ℝ) - b ≤ ((a - b : ℕ):ℝ) := by
  have : (a:ℤ) - b ≤ ((a - b : ℕ):ℤ) := by omega
  exact_mod_cast this

theorem cdivQ_eq (x : ℕ) : cdivQ x = (x + 17179869183) / 17179869184 := by
  have : cdivQ x = (Nat.add x Q1) / 2^34 := Nat.shiftRight_eq_div_pow _ 34
  rw [this]; norm_num [Q1, Q]

theorem cdivQ_ge (x : ℕ) : (x:ℝ) ≤ (Q:ℝ) * (cdivQ x : ℕ) := by
  have : (x:ℕ) ≤ 17179869184 * ((x + 17179869183) / 17179869184) := by omega
  rw [cdivQ_eq]; simp only [Q]; exact_mod_cast this

theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h]; simp [h]
  · have : Nat.ble a b = false := by
      cases e : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h
    rw [this]; simp; omega

theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h]; simp [h]
  · have : Nat.ble a b = false := by
      cases e : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h
    rw [this]; simp; omega

theorem shK_eq (x : ℕ) : shK x = K * x := by
  have : shK x = x * 2^100 := Nat.shiftLeft_eq x 100
  rw [this]; norm_num [K]; ring

/-- Lower end of an encoded result from a bound `n ≥ KQ - m` on its numerator. -/
theorem lower_of (n : ℕ) (z m : ℝ) (hn : (K:ℝ) * Q - m ≤ n) (hm : m ≤ z * Q * Q) :
    (lo ⟨cdivQ n, 0⟩ : ℝ) ≤ z * Q := by
  have h1 := cdivQ_ge n
  have hq := Q_pos
  rw [lo_real]
  have : ((K:ℝ) - (cdivQ n : ℕ)) * Q ≤ z * Q * Q := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) hq

theorem upper_of (n : ℕ) (z m : ℝ) (hn : (K:ℝ) * Q + m ≤ n) (hm : z * Q * Q ≤ m) :
    z * Q ≤ (hi ⟨0, cdivQ n⟩ : ℝ) := by
  have h1 := cdivQ_ge n
  have hq := Q_pos
  rw [hi_real]
  have : z * Q * Q ≤ ((cdivQ n : ℕ) - (K:ℝ)) * Q := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) hq

/-! ## Additive operations -/

theorem add_mem {a b : NI} {x y : ℝ} (ha : mem a x) (hb : mem b y) : mem (a.add b) (x+y) := by
  have l1 := natsub (a.L + b.L) K
  have h1 := natsub (a.H + b.H) K
  push_cast at l1 h1
  unfold mem at *; rw [lo_real, hi_real] at *
  simp only [NI.add, Nat.add_eq, Nat.sub_eq]
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem neg_mem {a : NI} {x : ℝ} (ha : mem a x) : mem a.neg (-x) := by
  unfold mem at *; rw [lo_real, hi_real] at *
  simp only [NI.neg]
  constructor <;> nlinarith [ha.1, ha.2]

theorem sub_mem {a b : NI} {x y : ℝ} (ha : mem a x) (hb : mem b y) : mem (a.sub b) (x-y) := by
  have l1 := natsub (a.L + b.H) K
  have h1 := natsub (a.H + b.L) K
  push_cast at l1 h1
  unfold mem at *; rw [lo_real, hi_real] at *
  simp only [NI.sub, Nat.add_eq, Nat.sub_eq]
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem pos_mem {a : NI} {x : ℝ} (ha : mem a x) : mem a.pos (max 0 x) := by
  unfold mem at *; rw [lo_real, hi_real] at *
  simp only [NI.pos, nmin_eq, nmax_eq]
  have hq := Q_pos
  constructor
  · rcases le_total a.L K with h | h
    · rw [min_eq_right h]; nlinarith [le_max_right 0 x]
    · rw [min_eq_left h]; nlinarith [le_max_left 0 x]
  · rcases le_total K a.H with h | h
    · rw [max_eq_right h]
      have hk : (K:ℝ) ≤ a.H := by exact_mod_cast h
      rcases le_total 0 x with hx | hx
      · rw [max_eq_right hx]; exact ha.2
      · rw [max_eq_left hx]; nlinarith
    · rw [max_eq_left h]
      have hk : (a.H:ℝ) ≤ K := by exact_mod_cast h
      rcases le_total 0 x with hx | hx
      · rw [max_eq_right hx]; nlinarith
      · rw [max_eq_left hx]; simp

theorem hull_left {a b : NI} {x : ℝ} (ha : mem a x) : mem (a.hull b) x := by
  unfold mem at *; rw [lo_real, hi_real] at *
  simp only [NI.hull, nmax_eq]
  have l : (a.L:ℝ) ≤ (max a.L b.L : ℕ) := by exact_mod_cast le_max_left _ _
  have h : (a.H:ℝ) ≤ (max a.H b.H : ℕ) := by exact_mod_cast le_max_left _ _
  constructor <;> linarith [ha.1, ha.2]

theorem hull_right {a b : NI} {x : ℝ} (hb : mem b x) : mem (a.hull b) x := by
  unfold mem at *; rw [lo_real, hi_real] at *
  simp only [NI.hull, nmax_eq]
  have l : (b.L:ℝ) ≤ (max a.L b.L : ℕ) := by exact_mod_cast le_max_right _ _
  have h : (b.H:ℝ) ≤ (max a.H b.H : ℕ) := by exact_mod_cast le_max_right _ _
  constructor <;> linarith [hb.1, hb.2]

theorem meet_mem {a b : NI} {x : ℝ} (ha : mem a x) (hb : mem b x) : mem (a.meet b) x := by
  unfold mem at *; rw [lo_real, hi_real] at *
  simp only [NI.meet, nmin_eq]
  constructor
  · rcases le_total a.L b.L with h | h
    · rw [min_eq_left h]; exact ha.1
    · rw [min_eq_right h]; exact hb.1
  · rcases le_total a.H b.H with h | h
    · rw [min_eq_left h]; exact ha.2
    · rw [min_eq_right h]; exact hb.2

theorem pt_mem (v : ℕ) (hv : v ≤ K) : mem (NI.pt v) ((v:ℝ) / Q) := by
  unfold mem; rw [lo_real, hi_real]
  simp only [NI.pt, Nat.sub_eq, Nat.add_eq]
  rw [div_mul_cancel₀ _ Q_pos.ne']
  push_cast [hv]
  constructor <;> linarith

theorem ofNat_mem {l h : ℕ} (hl : l ≤ K) {x : ℝ} (hx : (l:ℝ) ≤ x * Q ∧ x * Q ≤ (h:ℝ)) :
    mem (NI.ofNat l h) x := by
  unfold mem; rw [lo_real, hi_real]
  simp only [NI.ofNat, Nat.sub_eq, Nat.add_eq]
  push_cast [hl]
  constructor <;> linarith [hx.1, hx.2]

theorem zero_mem : mem zero 0 := by
  unfold mem; rw [lo_real, hi_real]; simp [zero]

theorem one_mem : mem one 1 := by
  have := pt_mem Q (by norm_num [Q, K])
  rwa [div_self Q_pos.ne'] at this

/-! ## Products -/

/-- The four endpoint products bound a product of reals in two intervals. -/
theorem prod_bounds {l1 h1 l2 h2 x y : ℝ} (hx : l1 ≤ x ∧ x ≤ h1) (hy : l2 ≤ y ∧ y ≤ h2) :
    (x*y ≥ l1*l2 ∨ x*y ≥ l1*h2 ∨ x*y ≥ h1*l2 ∨ x*y ≥ h1*h2) ∧
    (x*y ≤ l1*l2 ∨ x*y ≤ l1*h2 ∨ x*y ≤ h1*l2 ∨ x*y ≤ h1*h2) := by
  constructor
  · rcases le_total 0 y with py | ny
    · rcases le_total 0 l1 with pl | nl
      · left; nlinarith [mul_le_mul_of_nonneg_right hx.1 py, mul_le_mul_of_nonneg_left hy.1 pl]
      · right; left; nlinarith [mul_le_mul_of_nonneg_right hx.1 py, mul_le_mul_of_nonpos_left hy.2 nl]
    · rcases le_total 0 h1 with ph | nh
      · right; right; left
        nlinarith [mul_le_mul_of_nonpos_right hx.2 ny, mul_le_mul_of_nonneg_left hy.1 ph]
      · right; right; right
        nlinarith [mul_le_mul_of_nonpos_right hx.2 ny, mul_le_mul_of_nonpos_left hy.2 nh]
  · rcases le_total 0 y with py | ny
    · rcases le_total 0 h1 with ph | nh
      · right; right; right
        nlinarith [mul_le_mul_of_nonneg_right hx.2 py, mul_le_mul_of_nonneg_left hy.2 ph]
      · right; right; left
        nlinarith [mul_le_mul_of_nonneg_right hx.2 py, mul_le_mul_of_nonpos_left hy.1 nh]
    · rcases le_total 0 l1 with pl | nl
      · right; left; nlinarith [mul_le_mul_of_nonpos_right hx.1 ny, mul_le_mul_of_nonneg_left hy.2 pl]
      · left; nlinarith [mul_le_mul_of_nonpos_right hx.1 ny, mul_le_mul_of_nonpos_left hy.1 nl]

section prods
variable (a b : NI)
local notation "l1" => (lo a : ℝ)
local notation "h1" => (hi a : ℝ)
local notation "l2" => (lo b : ℝ)
local notation "h2" => (hi b : ℝ)


theorem nLL_ge : (K:ℝ) * Q - l1 * l2 ≤ (nLL a b : ℝ) := by
  simp only [nLL, shK_eq, KQKK, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _)
  push_cast; rw [lo_real, lo_real]; exact le_of_eq (by ring)
theorem nLH_ge : (K:ℝ) * Q - l1 * h2 ≤ (nLH a b : ℝ) := by
  simp only [nLH, shK_eq, KQKK, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _)
  push_cast; rw [lo_real, hi_real]; exact le_of_eq (by ring)
theorem nHL_ge : (K:ℝ) * Q - h1 * l2 ≤ (nHL a b : ℝ) := by
  simp only [nHL, shK_eq, KQKK, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _)
  push_cast; rw [hi_real, lo_real]; exact le_of_eq (by ring)
theorem nHH_ge : (K:ℝ) * Q - h1 * h2 ≤ (nHH a b : ℝ) := by
  simp only [nHH, shK_eq, KQKK, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _)
  push_cast; rw [hi_real, hi_real]; exact le_of_eq (by ring)
theorem pLL_ge : (K:ℝ) * Q + l1 * l2 ≤ (pLL a b : ℝ) := by
  simp only [pLL, shK_eq, KQKK, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _)
  push_cast; rw [lo_real, lo_real]; exact le_of_eq (by ring)
theorem pLH_ge : (K:ℝ) * Q + l1 * h2 ≤ (pLH a b : ℝ) := by
  simp only [pLH, shK_eq, KQKK, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _)
  push_cast; rw [lo_real, hi_real]; exact le_of_eq (by ring)
theorem pHL_ge : (K:ℝ) * Q + h1 * l2 ≤ (pHL a b : ℝ) := by
  simp only [pHL, shK_eq, KQKK, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _)
  push_cast; rw [hi_real, lo_real]; exact le_of_eq (by ring)
theorem pHH_ge : (K:ℝ) * Q + h1 * h2 ≤ (pHH a b : ℝ) := by
  simp only [pHH, shK_eq, KQKK, KQ, KK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine le_trans ?_ (natsub _ _)
  push_cast; rw [hi_real, hi_real]; exact le_of_eq (by ring)
end prods

theorem nmax4 (n1 n2 n3 n4 : ℕ) :
    (n1:ℝ) ≤ (nmax (nmax n1 n2) (nmax n3 n4) : ℕ) ∧ (n2:ℝ) ≤ (nmax (nmax n1 n2) (nmax n3 n4) : ℕ) ∧
    (n3:ℝ) ≤ (nmax (nmax n1 n2) (nmax n3 n4) : ℕ) ∧ (n4:ℝ) ≤ (nmax (nmax n1 n2) (nmax n3 n4) : ℕ) := by
  simp only [nmax_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact_mod_cast (by omega)

theorem mulGen_mem {a b : NI} {x y : ℝ} (ha : mem a x) (hb : mem b y) : mem (a.mulGen b) (x*y) := by
  unfold mem at ha hb
  have hq := Q_pos
  obtain ⟨pl, ph⟩ := prod_bounds ha hb
  have e : x * Q * (y * Q) = x * y * Q * Q := by ring
  rw [e] at pl ph
  obtain ⟨a1, a2, a3, a4⟩ := nmax4 (nLL a b) (nLH a b) (nHL a b) (nHH a b)
  obtain ⟨b1, b2, b3, b4⟩ := nmax4 (pLL a b) (pLH a b) (pHL a b) (pHH a b)
  have := nLL_ge a b; have := nLH_ge a b; have := nHL_ge a b; have := nHH_ge a b
  have := pLL_ge a b; have := pLH_ge a b; have := pHL_ge a b; have := pHH_ge a b
  constructor
  · have hl := lower_of (nmax (nmax (nLL a b) (nLH a b)) (nmax (nHL a b) (nHH a b))) (x*y) (x*y*Q*Q)
      (by rcases pl with h | h | h | h <;> linarith) le_rfl
    simpa [NI.mulGen, lo] using! hl
  · have hh := upper_of (nmax (nmax (pLL a b) (pLH a b)) (nmax (pHL a b) (pHH a b))) (x*y) (x*y*Q*Q)
      (by rcases ph with h | h | h | h <;> linarith) le_rfl
    simpa [NI.mulGen, hi] using! hh

theorem mul_mem {a b : NI} {x y : ℝ} (ha : mem a x) (hb : mem b y) : mem (a.mul b) (x*y) := by
  unfold NI.mul
  split_ifs with h
  · simp only [Bool.and_eq_true, Nat.ble_eq] at h
    unfold mem at ha hb
    have hq := Q_pos
    have l1 : (0:ℝ) ≤ lo a := by rw [lo_real]; have : (a.L:ℝ) ≤ K := by exact_mod_cast h.1
                                 linarith
    have l2 : (0:ℝ) ≤ lo b := by rw [lo_real]; have : (b.L:ℝ) ≤ K := by exact_mod_cast h.2
                                 linarith
    have := nLL_ge a b; have := pHH_ge a b
    have xq : 0 ≤ x * Q := l1.trans ha.1
    have yq : 0 ≤ y * Q := l2.trans hb.1
    have low : (lo a : ℝ) * lo b ≤ x * y * Q * Q := by
      have := mul_le_mul ha.1 hb.1 l2 xq; nlinarith
    have up : x * y * Q * Q ≤ (hi a : ℝ) * hi b := by
      have := mul_le_mul ha.2 hb.2 yq (xq.trans ha.2); nlinarith
    constructor
    · have hl := lower_of (nLL a b) (x*y) (x*y*Q*Q) (by linarith) le_rfl
      simpa [lo] using! hl
    · have hh := upper_of (pHH a b) (x*y) (x*y*Q*Q) (by linarith) le_rfl
      simpa [hi] using! hh
  · exact mulGen_mem ha hb

end
end KReplay
