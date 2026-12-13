import ReplayRatio
import ReplayProg
import Subdivision

/-! # Leaf tests: natural and centered enclosures, exterior and tube -/
namespace KReplay
open KMeansCentered KMeansKernel

noncomputable section
attribute [local irreducible] K Q QQ KQ KK KQKK K2 K12

/-- The rational region of an integer box (grid scale `Q`). -/
def region (b : Box) : Region :=
  ![⟨(b.xl:ℚ)/Q, (b.xh:ℚ)/Q⟩, ⟨(b.vl:ℚ)/Q, (b.vh:ℚ)/Q⟩, ⟨(b.ul:ℚ)/Q, (b.uh:ℚ)/Q⟩,
    ⟨(b.zl:ℚ)/Q, (b.zh:ℚ)/Q⟩]

def Box.valid (b : Box) : Prop :=
  b.xl ≤ b.xh ∧ b.xh ≤ Q ∧ b.vl ≤ b.vh ∧ b.vh ≤ Q ∧ b.ul ≤ b.uh ∧ b.uh ≤ Q ∧ b.zl ≤ b.zh ∧ b.zh ≤ Q

theorem coord {l h : ℕ} {x : ℝ} (hx : (KMeansBox.Box.mk ((l:ℚ)/Q) ((h:ℚ)/Q)).holds x) :
    (l:ℝ) ≤ x * Q ∧ x * Q ≤ h := by
  have hq := Q_pos
  simp only [KMeansBox.Box.holds] at hx; push_cast at hx
  exact ⟨(div_le_iff₀ hq).mp hx.1, (le_div_iff₀ hq).mp hx.2⟩

theorem in_region {b : Box} {p : Fin 4 → ℝ} (hp : ∀ i, (region b i).holds (p i)) :
    ((b.xl:ℝ) ≤ p 0 * Q ∧ p 0 * Q ≤ b.xh) ∧ ((b.vl:ℝ) ≤ p 1 * Q ∧ p 1 * Q ≤ b.vh) ∧
    ((b.ul:ℝ) ≤ p 2 * Q ∧ p 2 * Q ≤ b.uh) ∧ ((b.zl:ℝ) ≤ p 3 * Q ∧ p 3 * Q ≤ b.zh) :=
  ⟨coord (hp 0), coord (hp 1), coord (hp 2), coord (hp 3)⟩

theorem le_K {n : ℕ} (h : n ≤ Q) : n ≤ K := h.trans Q_le_K

theorem nonneg_of_Q {y : ℝ} {n : ℕ} (h : (n:ℝ) ≤ y * Q) : 0 ≤ y := by
  have hq := Q_pos
  have : (0:ℝ) * Q ≤ y * Q := by rw [zero_mul]; exact le_trans (Nat.cast_nonneg n) h
  exact le_of_mul_le_mul_right this hq

theorem le_of_Q {y z : ℝ} (h : y * Q ≤ z * Q) : y ≤ z := le_of_mul_le_mul_right h Q_pos

/-! ## Relations for the generic program -/

theorem pt_mul_Q (n : ℕ) (hn : n * Q ≤ K) : mem (NI.pt (n * Q)) (n:ℝ) := by
  have := pt_mem (n * Q) hn
  have hq := Q_pos
  rwa [Nat.cast_mul, mul_div_assoc, div_self hq.ne', mul_one] at this

theorem iops_rel : OpsRel mem iops rops :=
  ⟨add_mem, sub_mem, mul_mem, sq_mem, pos_mem, one_mem,
   by simpa using! pt_mul_Q 4 (by norm_num [Q, K]), by simpa using! pt_mul_Q 8 (by norm_num [Q, K]),
   by simpa using! pt_mul_Q 9 (by norm_num [Q, K])⟩

theorem jops_rel (h : Fin 4 → ℝ) : OpsRel (fun (j : J) (p : ℝ × ℝ) => JH h j p.1 p.2) jops pops :=
  ⟨add_jh, sub_jh, mul_jh, sq_jh, pos_jh, lift_jh one_mem,
   lift_jh (by simpa using! pt_mul_Q 4 (by norm_num [Q, K])),
   lift_jh (by simpa using! pt_mul_Q 8 (by norm_num [Q, K])),
   lift_jh (by simpa using! pt_mul_Q 9 (by norm_num [Q, K]))⟩

theorem c2125_mem : mem c2125 ((21:ℝ)/25) := by
  have := divint_mem (pt_mul_Q 21 (by norm_num [Q, K])) 25 (by norm_num)
  simpa using! this

theorem tq_cast (t : ℕ) : (((t:ℚ)/Q : ℚ) : ℝ) = (t:ℝ)/Q := by push_cast; ring

theorem tq_bounds (t : ℕ) (ht : t ≤ Q) : (0:ℚ) ≤ (t:ℚ)/Q ∧ (t:ℚ)/Q ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_one (by norm_num [Q])]; exact_mod_cast ht

theorem clampW_mem {W0 : NI} {w : ℝ} (hW : mem W0 w) (hw : 0 ≤ w) : mem ⟨nmin W0.L K, W0.H⟩ w := by
  have hq := Q_pos
  unfold mem at *; rw [lo_real, hi_real] at *
  simp only [nmin_eq]
  refine ⟨?_, hW.2⟩
  rcases le_total W0.L K with h | h
  · rw [min_eq_left h]; exact hW.1
  · rw [min_eq_right h]; simp; positivity

/-- The natural inputs enclose the real inputs at every point of a valid box. -/
theorem natIns_rel (b : Box) (hv : b.valid) (e f : Bool) (t t' : ℕ) (ht : t ≤ Q) (ht' : t' ≤ Q)
    (p : Fin 4 → ℝ) (hp : ∀ i, (region b i).holds (p i)) (hu : 0 ≤ p 2) (hz : 0 ≤ p 3)
    (hw : p 2 + p 3 < 1)
    (hd : (natIns b (moments b.xl) (moments b.xh) e f t t').2 = true) :
    InsRel mem (natIns b (moments b.xl) (moments b.xh) e f t t').1
      (realIns p e f ((t:ℚ)/Q) ((t':ℚ)/Q)) := by
  obtain ⟨hx, hvv, hU, hZ⟩ := in_region hp
  obtain ⟨xlh, xhQ, vlh, vhQ, ulh, uhQ, zlh, zhQ⟩ := hv
  have mU : mem (NI.ofNat b.ul b.uh) (p 2) := ofNat_mem (le_K (ulh.trans uhQ)) hU
  have mZ : mem (NI.ofNat b.zl b.zh) (p 3) := ofNat_mem (le_K (zlh.trans zhQ)) hZ
  have mW0 := sub_mem (sub_mem one_mem mU) mZ
  have Wpos : 0 < 1 - p 2 - p 3 := by linarith
  have mW := clampW_mem mW0 Wpos.le
  have mJ1 := moment_interval_mem b.xl b.xh 1 (xlh.trans xhQ) xhQ hx.1 hx.2
  have mtau := mul_mem c2125_mem mJ1
  simp only [natIns, Bool.and_eq_true] at hd
  refine ⟨ofNat_mem (le_K (xlh.trans xhQ)) hx, ofNat_mem (le_K (vlh.trans vhQ)) hvv, mU, mZ, mW,
    moment_interval_mem b.xl b.xh 0 (xlh.trans xhQ) xhQ hx.1 hx.2, mJ1, mtau,
    multI_mem e _ _ _ _ mU mW hu Wpos, multI_mem f _ _ _ _ mZ mW hz Wpos, ?_, ?_, ?_, ?_⟩
  · have := inv_mem (sub_mem one_mem (mul_mem mtau (pt_mem t (le_K ht)))) hd.1
    simpa [realIns, tq_cast] using! this
  · have := inv_mem (sub_mem one_mem (mul_mem mtau (pt_mem t' (le_K ht')))) hd.2
    simpa [realIns, tq_cast] using! this
  · simpa [realIns, tq_cast] using! pt_mem t (le_K ht)
  · simpa [realIns, tq_cast] using! pt_mem t' (le_K ht')

theorem natTest_sound {g : Four NI} {r : Four ℝ} (hr : FourRel mem g r) (h : natTest g = true) :
    r.g00 ≤ 0 ∧ r.g01 ≤ 0 ∧ r.g10 ≤ 0 ∧ r.g11 ≤ 0 := by
  have hq := Q_pos
  simp only [natTest, NI.nonpos, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have one {a : NI} {x : ℝ} (hm : mem a x) (hh : a.H ≤ K) : x ≤ 0 := by
    unfold mem at hm; rw [hi_real] at hm
    have : (a.H:ℝ) ≤ K := by exact_mod_cast hh
    nlinarith [hm.2]
  exact ⟨one hr.1 h1, one hr.2.1 h2, one hr.2.2.1 h3, one hr.2.2.2 h4⟩

/-- Natural leaves certify their region. -/
theorem natCheck_sound (b : Box) (hv : b.valid) (e f : Bool) (t t' : ℕ) (ht : t ≤ Q) (ht' : t' ≤ Q)
    (hok : natCheck b (clockOf b) e f t t' = true) : Certified (region b) e f := by
  intro p hp hu hz hw _ _
  obtain ⟨t0, t1⟩ := tq_bounds t ht
  obtain ⟨t0', t1'⟩ := tq_bounds t' ht'
  refine ⟨(t:ℚ)/Q, (t':ℚ)/Q, t0, t1, t0', t1', ?_⟩
  simp only [natCheck, clockOf, Bool.and_eq_true] at hok
  have rel := natIns_rel b hv e f t t' ht ht' p hp hu hz hw hok.1
  have four := gaps_rel iops_rel e f rel
  have x0 : 0 ≤ p 0 := nonneg_of_Q (in_region hp).1.1
  obtain ⟨r00, r01, r10, r11⟩ := real_gaps p e f _ _ x0 t1 t1'
  have s := natTest_sound four hok.2
  rw [r00, r01, r10, r11] at s
  intro bb bb'
  cases bb <;> cases bb'
  · exact s.1
  · exact s.2.1
  · exact s.2.2.1
  · exact s.2.2.2

/-! ## Exterior and tube -/

theorem extCheck_sound (b : Box) (e f : Bool) (hok : extCheck b e f = true) : Certified (region b) e f := by
  intro p hp hu hz hw ho _
  have hq := Q_pos
  obtain ⟨_, _, hU, hZ⟩ := in_region hp
  simp only [extCheck, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hok
  exfalso
  rcases hok with h | ⟨rfl, h⟩
  · have : (Q:ℝ) ≤ b.ul + b.zl := by exact_mod_cast h
    nlinarith [hU.1, hZ.1]
  · have : (b.zh:ℝ) < b.ul := by exact_mod_cast h
    rcases ho with ⟨h1, h2⟩ | ⟨_, h3⟩
    · rw [h1] at h2; exact absurd h2 (by simp)
    · nlinarith [hU.1, hZ.2]

theorem ratio_band {y W : ℝ} (hW : 0 < W) (ylo : 969 * W ≤ 1000 * y) (yhi : 1000 * y ≤ 1031 * W) :
    |y / W - 1| ≤ 31/1000 := by
  rw [abs_le]
  have a : (969:ℝ)/1000 ≤ y / W := by rw [le_div_iff₀ hW]; linarith
  have b : y / W ≤ (1031:ℝ)/1000 := by rw [div_le_iff₀ hW]; linarith
  constructor <;> linarith

theorem tubeCheck_sound (b : Box) (hv : b.valid) (e f : Bool) (hok : tubeCheck b e f = true) :
    Certified (region b) e f := by
  intro p hp hu hz hw _ htube
  have hq := Q_pos
  exfalso; apply htube
  obtain ⟨hx, hvv, hU, hZ⟩ := in_region hp
  obtain ⟨xlh, xhQ, vlh, vhQ, ulh, uhQ, zlh, zhQ⟩ := hv
  simp only [tubeCheck, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨he, hf⟩, hW⟩, hxl⟩, hwh⟩, hu1⟩, hu2⟩, hz1⟩, hz2⟩ := hok
  simp only [Bool.not_eq_true'] at he hf
  simp only [Nat.ble_eq, Nat.blt_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at hW hxl hwh hu1 hu2 hz1 hz2
  have sW : b.ul + b.zl ≤ b.uh + b.zh := Nat.add_le_add ulh zlh
  have Wl : ((Q - (b.uh + b.zh) : ℕ):ℝ) = Q - b.uh - b.zh := by
    rw [Nat.cast_sub hW.le]; push_cast; ring
  have Wh : ((Q - (b.ul + b.zl) : ℕ):ℝ) = Q - b.ul - b.zl := by
    rw [Nat.cast_sub (sW.trans hW.le)]; push_cast; ring
  -- hu1 : 969 Wh ≤ 1000 ul, hu2 : 1000 uh ≤ 1031 Wl, hz1 : 969 Wh ≤ 1000 zl, hz2 : 1000 zh ≤ 1031 Wl
  have u1 : (969:ℝ) * (Q - b.ul - b.zl) ≤ 1000 * b.ul := by
    have := (show ((969 * (Q - (b.ul + b.zl)) : ℕ):ℝ) ≤ ((1000 * b.ul : ℕ):ℝ) by exact_mod_cast hu1)
    push_cast at this; rw [Wh] at this; linarith
  have u2 : (1000:ℝ) * b.uh ≤ 1031 * (Q - b.uh - b.zh) := by
    have := (show ((1000 * b.uh : ℕ):ℝ) ≤ ((1031 * (Q - (b.uh + b.zh)) : ℕ):ℝ) by exact_mod_cast hu2)
    push_cast at this; rw [Wl] at this; linarith
  have z1 : (969:ℝ) * (Q - b.ul - b.zl) ≤ 1000 * b.zl := by
    have := (show ((969 * (Q - (b.ul + b.zl)) : ℕ):ℝ) ≤ ((1000 * b.zl : ℕ):ℝ) by exact_mod_cast hz1)
    push_cast at this; rw [Wh] at this; linarith
  have z2 : (1000:ℝ) * b.zh ≤ 1031 * (Q - b.uh - b.zh) := by
    have := (show ((1000 * b.zh : ℕ):ℝ) ≤ ((1031 * (Q - (b.uh + b.zh)) : ℕ):ℝ) by exact_mod_cast hz2)
    push_cast at this; rw [Wl] at this; linarith
  have Wpos : 0 < 1 - p 2 - p 3 := by linarith
  -- W*Q lies between Wl and Wh
  have WQl : (Q:ℝ) - b.uh - b.zh ≤ (1 - p 2 - p 3) * Q := by linarith [hU.2, hZ.2]
  have WQh : (1 - p 2 - p 3) * Q ≤ (Q:ℝ) - b.ul - b.zl := by linarith [hU.1, hZ.1]
  refine ⟨he, hf, ?_, ratio_band Wpos ?_ ?_, ratio_band Wpos ?_ ?_⟩
  rotate_left
  · apply le_of_Q; linarith [hU.1]
  · apply le_of_Q; linarith [hU.2]
  · apply le_of_Q; linarith [hZ.1]
  · apply le_of_Q; linarith [hZ.2]
  -- (1-x) v ≤ wh/Q ≤ 31/1000
  have c := cdivQ_ge ((Q - b.xl) * b.vh)
  rw [Nat.cast_mul, Nat.cast_sub hxl] at c
  have whr : ((cdivQ ((Q - b.xl) * b.vh) : ℕ):ℝ) * 1000 ≤ 31 * Q := by exact_mod_cast hwh
  have a1 : (1 - p 0) * Q ≤ (Q:ℝ) - b.xl := by linarith [hx.1]
  have xhr : (b.xh:ℝ) ≤ Q := by exact_mod_cast xhQ
  have a0 : 0 ≤ (1 - p 0) * Q := by linarith [hx.2]
  have v0 : 0 ≤ p 1 * Q := le_trans (Nat.cast_nonneg _) hvv.1
  have prod : ((1 - p 0) * Q) * (p 1 * Q) ≤ ((Q:ℝ) - b.xl) * b.vh :=
    mul_le_mul a1 hvv.2 v0 (by linarith)
  have e1 : ((1 - p 0) * Q) * (p 1 * Q) = ((1 - p 0) * p 1) * (Q * Q) := by ring
  have hqq : (0:ℝ) < Q * Q := by positivity
  have s1 : ((1 - p 0) * p 1) * (Q * Q) ≤ ((Q:ℝ) - b.xl) * b.vh := by rw [← e1]; exact prod
  have s3 : (Q:ℝ) * ((cdivQ ((Q - b.xl) * b.vh) : ℕ):ℝ) ≤ Q * (31 * Q / 1000) :=
    mul_le_mul_of_nonneg_left (by linarith [whr]) hq.le
  have e2 : (Q:ℝ) * (31 * Q / 1000) = 31 / 1000 * (Q * Q) := by ring
  have s4 : ((1 - p 0) * p 1) * (Q * Q) ≤ 31 / 1000 * (Q * Q) := by linarith [s1, c, s3, e2]
  exact le_of_mul_le_mul_right s4 hqq

/-! ## Centered leaves -/

noncomputable def pairIns (p c : Fin 4 → ℝ) (e f : Bool) (t t' : ℚ) : Ins (ℝ × ℝ) :=
  let a := realIns p e f t t'
  let b := realIns c e f t t'
  ⟨(a.x, b.x), (a.v, b.v), (a.U, b.U), (a.Z, b.Z), (a.W, b.W), (a.J0, b.J0), (a.J1, b.J1),
   (a.tau, b.tau), (a.mE, b.mE), (a.mF, b.mF), (a.V, b.V), (a.V', b.V'), (a.t, b.t), (a.t', b.t')⟩

theorem pairIns_fst (p c : Fin 4 → ℝ) (e f : Bool) (t t' : ℚ) :
    (pairIns p c e f t t').fst = realIns p e f t t' := rfl
theorem pairIns_snd (p c : Fin 4 → ℝ) (e f : Bool) (t t' : ℚ) :
    (pairIns p c e f t t').snd = realIns c e f t t' := rfl

theorem jetIns_rel (b : Box) (hv : b.valid) (e f : Bool) (t t' : ℕ) (ht : t ≤ Q) (ht' : t' ≤ Q)
    (p c : Fin 4 → ℝ) (hp : ∀ i, (region b i).holds (p i)) (hc : ∀ i, (region b i).holds (c i))
    (hpu : 0 ≤ p 2) (hcu : 0 ≤ c 2) (hpz : 0 ≤ p 3) (hcz : 0 ≤ c 3)
    (hd : (jetIns b (clockOf b) e f t t').2 = true) :
    InsRel (fun (j : J) (q : ℝ × ℝ) => JH (fun i => p i - c i) j q.1 q.2)
      (jetIns b (clockOf b) e f t t').1 (pairIns p c e f ((t:ℚ)/Q) ((t':ℚ)/Q)) := by
  obtain ⟨px, pv, pU, pZ⟩ := in_region hp
  obtain ⟨cx, cv, cU, cZ⟩ := in_region hc
  obtain ⟨xlh, xhQ, vlh, vhQ, ulh, uhQ, zlh, zhQ⟩ := hv
  simp only [jetIns, Bool.and_eq_true] at hd
  obtain ⟨⟨hd1, hd2⟩, hW⟩ := hd
  set h : Fin 4 → ℝ := fun i => p i - c i with hh
  have mx (y : ℝ) (hy : (b.xl:ℝ) ≤ y * Q ∧ y * Q ≤ b.xh) := ofNat_mem (le_K (xlh.trans xhQ)) hy
  have mv (y : ℝ) (hy : (b.vl:ℝ) ≤ y * Q ∧ y * Q ≤ b.vh) := ofNat_mem (le_K (vlh.trans vhQ)) hy
  have mU (y : ℝ) (hy : (b.ul:ℝ) ≤ y * Q ∧ y * Q ≤ b.uh) := ofNat_mem (le_K (ulh.trans uhQ)) hy
  have mZ (y : ℝ) (hy : (b.zl:ℝ) ≤ y * Q ∧ y * Q ≤ b.zh) := ofNat_mem (le_K (zlh.trans zhQ)) hy
  have jx : JH h ⟨NI.ofNat b.xl b.xh, one, zero, zero, zero⟩ (p 0) (c 0) :=
    ⟨mx _ px, mx _ cx, 1, 0, 0, 0, one_mem, zero_mem, zero_mem, zero_mem, by simp [hh]⟩
  have jv : JH h ⟨NI.ofNat b.vl b.vh, zero, one, zero, zero⟩ (p 1) (c 1) :=
    ⟨mv _ pv, mv _ cv, 0, 1, 0, 0, zero_mem, one_mem, zero_mem, zero_mem, by simp [hh]⟩
  have jU : JH h ⟨NI.ofNat b.ul b.uh, zero, zero, one, zero⟩ (p 2) (c 2) :=
    ⟨mU _ pU, mU _ cU, 0, 0, 1, 0, zero_mem, zero_mem, one_mem, zero_mem, by simp [hh]⟩
  have jZ : JH h ⟨NI.ofNat b.zl b.zh, zero, zero, zero, one⟩ (p 3) (c 3) :=
    ⟨mZ _ pZ, mZ _ cZ, 0, 0, 0, 1, zero_mem, zero_mem, zero_mem, one_mem, by simp [hh]⟩
  have jW := sub_jh (sub_jh (lift_jh one_mem) jU) jZ
  have jm (k : ℕ) : JH h ⟨⟨(KReplay.moment b.xh k).L, (KReplay.moment b.xl k).H⟩,
      ⟨(KReplay.moment b.xl (k+1)).H, (KReplay.moment b.xh (k+1)).L⟩, zero, zero, zero⟩
      (KMeansClock.moment k (p 0)) (KMeansClock.moment k (c 0)) := by
    obtain ⟨s, hs, es⟩ := moment_secant_mem b.xl b.xh k (xlh.trans xhQ) xhQ px.1 px.2 cx.1 cx.2
    exact ⟨moment_interval_mem b.xl b.xh k (xlh.trans xhQ) xhQ px.1 px.2,
      moment_interval_mem b.xl b.xh k (xlh.trans xhQ) xhQ cx.1 cx.2, s, 0, 0, 0, hs, zero_mem,
      zero_mem, zero_mem, by rw [es]; simp [hh]⟩
  have jJ0 := jm 0
  have jJ1 := jm 1
  have jtau := mul_jh (lift_jh c2125_mem) jJ1
  have Wp := jW.1
  have Wc := jW.2.1
  have jmE := multJ_jh e (NI.ofNat b.ul b.uh) (NI.ofNat b.zl b.zh) _ true h (p 2) (c 2) (p 3) (c 3)
    (mU _ pU) (mU _ cU) (mZ _ pZ) (mZ _ cZ) Wp Wc hW hpu hcu (Or.inl ⟨rfl, rfl, rfl⟩)
  have Wp' : mem (((J.lift one).sub ⟨NI.ofNat b.ul b.uh, zero, zero, one, zero⟩).sub
      ⟨NI.ofNat b.zl b.zh, zero, zero, zero, one⟩).v (1 - p 3 - p 2) := by
    have e1 : (1:ℝ) - p 3 - p 2 = 1 - p 2 - p 3 := by ring
    rw [e1]; exact Wp
  have Wc' : mem (((J.lift one).sub ⟨NI.ofNat b.ul b.uh, zero, zero, one, zero⟩).sub
      ⟨NI.ofNat b.zl b.zh, zero, zero, zero, one⟩).v (1 - c 3 - c 2) := by
    have e1 : (1:ℝ) - c 3 - c 2 = 1 - c 2 - c 3 := by ring
    rw [e1]; exact Wc
  have jmF := multJ_jh f (NI.ofNat b.zl b.zh) (NI.ofNat b.ul b.uh) _ false h (p 3) (c 3) (p 2) (c 2)
    (mZ _ pZ) (mZ _ cZ) (mU _ pU) (mU _ cU) Wp' Wc' hW hpz hcz (Or.inr ⟨rfl, rfl, rfl⟩)
  have e2 : (1:ℝ) - p 3 - p 2 = 1 - p 2 - p 3 := by ring
  have e3 : (1:ℝ) - c 3 - c 2 = 1 - c 2 - c 3 := by ring
  rw [e2, e3] at jmF
  have jV := inv_jh (sub_jh (lift_jh one_mem) (mul_jh jtau (lift_jh (pt_mem t (le_K ht))))) hd1
  have jV' := inv_jh (sub_jh (lift_jh one_mem) (mul_jh jtau (lift_jh (pt_mem t' (le_K ht'))))) hd2
  refine ⟨jx, jv, jU, jZ, jW, jJ0, jJ1, jtau, jmE, jmF, ?_, ?_, ?_, ?_⟩
  · simpa [pairIns, realIns, tq_cast] using! jV
  · simpa [pairIns, realIns, tq_cast] using! jV'
  · simpa [pairIns, realIns, tq_cast] using! lift_jh (h := h) (pt_mem t (le_K ht))
  · simpa [pairIns, realIns, tq_cast] using! lift_jh (h := h) (pt_mem t' (le_K ht'))

theorem absmax_bound {d : NI} {g : ℝ} (hd : mem d g) : |g| * Q ≤ (d.absmax : ℝ) := by
  have hq := Q_pos
  unfold mem at hd; rw [lo_real, hi_real] at hd
  unfold NI.absmax
  have m := natsub (nmax d.L d.H) K
  rw [nmax_eq] at m ⊢
  have l1 : (d.L:ℝ) ≤ ((max d.L d.H : ℕ):ℝ) := by exact_mod_cast le_max_left _ _
  have l2 : (d.H:ℝ) ≤ ((max d.L d.H : ℕ):ℝ) := by exact_mod_cast le_max_right _ _
  rw [Nat.sub_eq]
  rcases le_total 0 g with g0 | g0
  · rw [abs_of_nonneg g0]; linarith [hd.2]
  · rw [abs_of_nonpos g0]; linarith [hd.1]

theorem rad_bound (l hgh : ℕ) (hlh : l ≤ hgh) (y : ℝ) (hy : (l:ℝ) ≤ y * Q ∧ y * Q ≤ hgh) :
    |y - (mid l hgh : ℝ) / Q| * Q ≤ (rad l hgh : ℝ) := by
  have hq := Q_pos
  have m1 : l ≤ mid l hgh := by unfold mid; simp only [Nat.add_eq, Nat.sub_eq, ndiv]; omega
  have m2 : mid l hgh ≤ hgh := by unfold mid; simp only [Nat.add_eq, Nat.sub_eq, ndiv]; omega
  unfold rad; simp only [Nat.sub_eq, nmax_eq]
  have e : |y - (mid l hgh : ℝ) / Q| * Q = |y * Q - mid l hgh| := by
    rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq, sub_mul, div_mul_cancel₀ _ hq.ne']
  rw [e, abs_le']
  have a1 : ((mid l hgh - l : ℕ):ℝ) = (mid l hgh : ℝ) - l := by rw [Nat.cast_sub m1]
  have a2 : ((hgh - mid l hgh : ℕ):ℝ) = (hgh:ℝ) - mid l hgh := by rw [Nat.cast_sub m2]
  have b1 : ((mid l hgh - l : ℕ):ℝ) ≤ ((max (mid l hgh - l) (hgh - mid l hgh) : ℕ):ℝ) := by
    exact_mod_cast le_max_left _ _
  have b2 : ((hgh - mid l hgh : ℕ):ℝ) ≤ ((max (mid l hgh - l) (hgh - mid l hgh) : ℕ):ℝ) := by
    exact_mod_cast le_max_right _ _
  constructor <;> linarith [hy.1, hy.2]

theorem cTest_sound {n : NI} {g : J} {cn : NI} {r0 r1 r2 r3 : ℕ} {x xc : ℝ} {h : Fin 4 → ℝ}
    (hn : mem n x) (hg : JH h g x xc) (hc : mem cn xc)
    (hr : |h 0| * Q ≤ r0 ∧ |h 1| * Q ≤ r1 ∧ |h 2| * Q ≤ r2 ∧ |h 3| * Q ≤ r3)
    (ok : cTest n g cn r0 r1 r2 r3 = true) : x ≤ 0 := by
  have hq := Q_pos
  simp only [cTest, Bool.or_eq_true, Nat.ble_eq, NI.nonpos] at ok
  rcases ok with ok | ok
  · obtain ⟨_, _, g0, g1, g2, g3, m0, m1, m2, m3, eq⟩ := hg
    have b0 := absmax_bound m0; have b1 := absmax_bound m1
    have b2 := absmax_bound m2; have b3 := absmax_bound m3
    have okr : ((cn.H * Q + (g.d0.absmax * r0 + g.d1.absmax * r1 + (g.d2.absmax * r2 + g.d3.absmax * r3)) : ℕ):ℝ)
        ≤ ((K * Q : ℕ):ℝ) := by
      simp only [Nat.add_eq, Nat.mul_eq, KQ] at ok; exact_mod_cast ok
    push_cast at okr
    have hcx : xc * Q ≤ (cn.H:ℝ) - K := by unfold mem at hc; rw [hi_real] at hc; exact hc.2
    have term (gi hi : ℝ) (a r : ℕ) (hb : |gi| * Q ≤ a) (hr : |hi| * Q ≤ r) :
        gi * hi * (Q * Q) ≤ (a:ℝ) * r := by
      have := mul_le_mul hb hr (by positivity) (le_trans (by positivity) hb)
      have : gi * hi ≤ |gi| * |hi| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith
    have t0 := term g0 (h 0) _ _ b0 hr.1
    have t1 := term g1 (h 1) _ _ b1 hr.2.1
    have t2 := term g2 (h 2) _ _ b2 hr.2.2.1
    have t3 := term g3 (h 3) _ _ b3 hr.2.2.2
    have hqq : (0:ℝ) < Q * Q := by positivity
    have hcx' : xc * Q * Q ≤ ((cn.H:ℝ) - K) * Q := mul_le_mul_of_nonneg_right hcx hq.le
    have ex : x * (Q * Q) = xc * Q * Q + (g0 * h 0 + g1 * h 1 + g2 * h 2 + g3 * h 3) * (Q * Q) := by
      rw [show x = xc + (x - xc) by ring, eq]; ring
    have key : x * (Q * Q) ≤ 0 := by
      rw [ex]
      have e2 : (g0 * h 0 + g1 * h 1 + g2 * h 2 + g3 * h 3) * (Q * Q) =
          g0 * h 0 * (Q * Q) + g1 * h 1 * (Q * Q) + g2 * h 2 * (Q * Q) + g3 * h 3 * (Q * Q) := by ring
      rw [e2]
      linarith
    by_contra hx; push Not at hx
    have := mul_pos hx hqq; linarith
  · unfold mem at hn; rw [hi_real] at hn
    have : (n.H:ℝ) ≤ K := by exact_mod_cast ok
    have : x * Q ≤ 0 * Q := by linarith [hn.2]
    exact le_of_Q this

/-- The center of a box. -/
noncomputable def center (b : Box) : Fin 4 → ℝ :=
  ![(mid b.xl b.xh : ℝ)/Q, (mid b.vl b.vh : ℝ)/Q, (mid b.ul b.uh : ℝ)/Q, (mid b.zl b.zh : ℝ)/Q]

theorem mid_le (l h : ℕ) (hlh : l ≤ h) : l ≤ mid l h ∧ mid l h ≤ h := by
  unfold mid; simp only [Nat.add_eq, Nat.sub_eq, ndiv]; omega

theorem center_box_valid (b : Box) (hv : b.valid) : (centerBox b).valid := by
  obtain ⟨xlh, xhQ, vlh, vhQ, ulh, uhQ, zlh, zhQ⟩ := hv
  refine ⟨le_rfl, ?_, le_rfl, ?_, le_rfl, ?_, le_rfl, ?_⟩ <;> simp only [centerBox]
  · exact (mid_le _ _ xlh).2.trans xhQ
  · exact (mid_le _ _ vlh).2.trans vhQ
  · exact (mid_le _ _ ulh).2.trans uhQ
  · exact (mid_le _ _ zlh).2.trans zhQ

theorem center_in (b : Box) (hv : b.valid) :
    (∀ i, (region b i).holds (center b i)) ∧ (∀ i, (region (centerBox b) i).holds (center b i)) := by
  obtain ⟨xlh, _, vlh, _, ulh, _, zlh, _⟩ := hv
  have one (l h : ℕ) (hlh : l ≤ h) :
      (KMeansBox.Box.mk ((l:ℚ)/Q) ((h:ℚ)/Q)).holds ((mid l h : ℝ)/Q) ∧
      (KMeansBox.Box.mk ((mid l h : ℚ)/Q) ((mid l h:ℚ)/Q)).holds ((mid l h : ℝ)/Q) := by
    obtain ⟨m1, m2⟩ := mid_le l h hlh
    have hq := Q_pos
    simp only [KMeansBox.Box.holds]; push_cast
    refine ⟨⟨?_, ?_⟩, le_rfl, le_rfl⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast m1) hq.le
    · exact div_le_div_of_nonneg_right (by exact_mod_cast m2) hq.le
  constructor <;> intro i <;> fin_cases i <;>
    simp only [region, center, centerBox, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_three] <;>
    first | exact (one _ _ xlh).1 | exact (one _ _ vlh).1 | exact (one _ _ ulh).1 | exact (one _ _ zlh).1 | exact (one _ _ xlh).2 | exact (one _ _ vlh).2 | exact (one _ _ ulh).2 | exact (one _ _ zlh).2

theorem cenCheck_sound (b : Box) (hv : b.valid) (e f : Bool) (t t' : ℕ) (ht : t ≤ Q) (ht' : t' ≤ Q)
    (hok : cenCheck b (clockOf b) e f t t' = true) : Certified (region b) e f := by
  intro p hp hu hz hw _ _
  have hq := Q_pos
  obtain ⟨t0, t1⟩ := tq_bounds t ht
  obtain ⟨t0', t1'⟩ := tq_bounds t' ht'
  refine ⟨(t:ℚ)/Q, (t':ℚ)/Q, t0, t1, t0', t1', ?_⟩
  unfold cenCheck at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h512, hn⟩, hj⟩, hc⟩, hT⟩ := hok
  set c := center b with hcdef
  obtain ⟨hcb, hcc⟩ := center_in b hv
  obtain ⟨xlh, xhQ, vlh, vhQ, ulh, uhQ, zlh, zhQ⟩ := hv
  have hv' : b.valid := ⟨xlh, xhQ, vlh, vhQ, ulh, uhQ, zlh, zhQ⟩
  obtain ⟨cx, cv, cU, cZ⟩ := in_region hcb
  have c2 : 0 ≤ c 2 := nonneg_of_Q cU.1
  have c3 : 0 ≤ c 3 := nonneg_of_Q cZ.1
  have c23 : c 2 + c 3 < 1 := by
    simp only [Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at h512
    have h5 : ((512 * (b.uh + b.zh) + Q : ℕ):ℝ) ≤ ((512 * Q : ℕ):ℝ) := by exact_mod_cast h512
    push_cast at h5
    have : (c 2 + c 3) * Q < 1 * Q := by linarith [cU.2, cZ.2]
    exact lt_of_mul_lt_mul_right this hq.le
  -- the three evaluations
  have nat := gaps_rel iops_rel e f (natIns_rel b hv' e f t t' ht ht' p hp hu hz hw hn)
  have cen := gaps_rel iops_rel e f
    (natIns_rel (centerBox b) (center_box_valid b hv') e f t t' ht ht' c hcc c2 c3 c23 hc)
  have jet := gaps_rel (jops_rel (fun i => p i - c i)) e f
    (jetIns_rel b hv' e f t t' ht ht' p c hp hcb hu c2 hz c3 hj)
  obtain ⟨j00, j01, j10, j11⟩ := gaps_pair e f (pairIns p c e f ((t:ℚ)/Q) ((t':ℚ)/Q))
  rw [pairIns_fst, pairIns_snd] at j00 j01 j10 j11
  have x0 : 0 ≤ p 0 := nonneg_of_Q (in_region hp).1.1
  have cx0 : 0 ≤ c 0 := nonneg_of_Q cx.1
  obtain ⟨r00, r01, r10, r11⟩ := real_gaps p e f _ _ x0 t1 t1'
  obtain ⟨s00, s01, s10, s11⟩ := real_gaps c e f _ _ cx0 t1 t1'
  have radp : |(fun i => p i - c i) 0| * Q ≤ (rad b.xl b.xh : ℝ) ∧
      |(fun i => p i - c i) 1| * Q ≤ (rad b.vl b.vh : ℝ) ∧
      |(fun i => p i - c i) 2| * Q ≤ (rad b.ul b.uh : ℝ) ∧
      |(fun i => p i - c i) 3| * Q ≤ (rad b.zl b.zh : ℝ) := by
    obtain ⟨px, pv, pU, pZ⟩ := in_region hp
    exact ⟨rad_bound _ _ xlh _ px, rad_bound _ _ vlh _ pv, rad_bound _ _ ulh _ pU, rad_bound _ _ zlh _ pZ⟩
  obtain ⟨⟨⟨T00, T01⟩, T10⟩, T11⟩ := hT
  have J00 := jet.1; have J01 := jet.2.1; have J10 := jet.2.2.1; have J11 := jet.2.2.2
  simp only [] at J00 J01 J10 J11
  rw [j00] at J00; rw [j01] at J01; rw [j10] at J10; rw [j11] at J11
  intro bb bb'
  cases bb <;> cases bb'
  · rw [← r00]; exact cTest_sound nat.1 J00 cen.1 radp T00
  · rw [← r01]; exact cTest_sound nat.2.1 J01 cen.2.1 radp T01
  · rw [← r10]; exact cTest_sound nat.2.2.1 J10 cen.2.2.1 radp T10
  · rw [← r11]; exact cTest_sound nat.2.2.2 J11 cen.2.2.2 radp T11

end
end KReplay
