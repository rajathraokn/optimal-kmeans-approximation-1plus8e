import ReplayJet
import ClockSecant

/-! # Clock moments from the integer Horner evaluation

`moment X k` encloses `J_k(X/Q)`. The 16-term outward Horner value encloses the
truncated series; the 24-term polynomial of `ClockInterval` is within `10^-23`
of the integral, and the eight extra terms are below `8/16!`. One grid unit on
each side absorbs both errors. -/
namespace KReplay
open KMeansClock
open private KMeansCentered.moment_tangent from ClockSecant


noncomputable section
attribute [local irreducible] K Q QQ KQ KK KQKK K2 K12

def hornerR (x : ℝ) (k : ℕ) : ℕ → ℝ → ℝ
  | 0, f => f
  | n+1, f => hornerR x k n (1/((k+n+1 : ℕ):ℝ) - x * f / ((n+1 : ℕ):ℝ))

theorem hornerR_eq (x : ℝ) (k : ℕ) : ∀ n f, hornerR x k n f =
    ∑ i ∈ Finset.range n, ((-x)^i / (i.factorial:ℝ)) / (((k+i : ℕ):ℝ)+1) + (-x)^n / n.factorial * f := by
  intro n
  induction n with
  | zero => intro f; simp [hornerR]
  | succ n ih =>
    intro f
    rw [hornerR, ih, Finset.sum_range_succ]
    have h1 : ((k+n+1 : ℕ):ℝ) = ((k+n : ℕ):ℝ) + 1 := by push_cast; ring
    have h2 : (((n+1).factorial : ℕ):ℝ) = (n+1) * (n.factorial:ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h3 : ((n+1 : ℕ):ℝ) = n + 1 := by push_cast; ring
    rw [h1, h2, h3]
    have f0 : (n.factorial:ℝ) ≠ 0 := by positivity
    have k0 : ((k+n : ℕ):ℝ) + 1 ≠ 0 := by positivity
    have n0 : (n:ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem hornerLoop_succ (x k n : ℕ) (f : NI) :
    hornerLoop x k (n+1) f = hornerLoop x k n (hornerStep x k n f) := by
  show Nat.rec (motive := fun _ => NI → NI) (fun f => f) (fun j rec f => rec (hornerStep x k j f))
    (Nat.succ n) f = _
  rfl

theorem horner_mem (X k : ℕ) (hX : X ≤ K) : ∀ n (F : NI) (φ : ℝ), mem F φ →
    mem (hornerLoop X k n F) (hornerR ((X:ℝ)/Q) k n φ) := by
  intro n
  induction n with
  | zero => intro F φ h; exact h
  | succ n ih =>
    intro F φ h
    rw [hornerLoop_succ, hornerR]
    apply ih
    unfold hornerStep
    exact sub_mem (divint_mem one_mem (k+n+1) (by omega))
      (divint_mem (mul_mem (pt_mem X hX) h) (n+1) (by omega))

/-- The eight omitted terms of the 24-term polynomial are tiny. -/
theorem tail_small (x : ℝ) (hx : |x| ≤ 1) (k : ℕ) :
    |∑ i ∈ Finset.range 24, ((-x)^i / (i.factorial:ℝ)) / (((k+i : ℕ):ℝ)+1) -
      ∑ i ∈ Finset.range 16, ((-x)^i / (i.factorial:ℝ)) / (((k+i : ℕ):ℝ)+1)| ≤ 8 / 20922789888000 := by
  have split : ∑ i ∈ Finset.range 24, ((-x)^i / (i.factorial:ℝ)) / (((k+i : ℕ):ℝ)+1) =
      ∑ i ∈ Finset.range 16, ((-x)^i / (i.factorial:ℝ)) / (((k+i : ℕ):ℝ)+1) +
      ∑ i ∈ Finset.Ico 16 24, ((-x)^i / (i.factorial:ℝ)) / (((k+i : ℕ):ℝ)+1) := by
    simp only [Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num)).symm
  rw [split, add_sub_cancel_left]
  have term : ∀ i ∈ Finset.Ico 16 24, |((-x)^i / (i.factorial:ℝ)) / (((k+i : ℕ):ℝ)+1)| ≤ 1 / 20922789888000 := by
    intro i hi
    obtain ⟨hi1, _⟩ := Finset.mem_Ico.mp hi
    rw [abs_div, abs_div, abs_pow, abs_neg]
    have p1 : |x|^i ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    have f1 : (20922789888000:ℝ) ≤ |(i.factorial:ℝ)| := by
      rw [abs_of_nonneg (by positivity)]
      have : Nat.factorial 16 ≤ i.factorial := Nat.factorial_le hi1
      have e : (Nat.factorial 16 : ℝ) = 20922789888000 := by norm_num [Nat.factorial]
      rw [← e]; exact_mod_cast this
    have d1 : (1:ℝ) ≤ |((k+i : ℕ):ℝ) + 1| := by
      rw [abs_of_nonneg (by positivity)]; have : (0:ℝ) ≤ ((k+i:ℕ):ℝ) := by positivity
      linarith
    have q1 : |x|^i / |(i.factorial:ℝ)| ≤ 1 / 20922789888000 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    calc |x|^i / |(i.factorial:ℝ)| / |((k+i : ℕ):ℝ) + 1| ≤ |x|^i / |(i.factorial:ℝ)| :=
          div_le_self (by positivity) d1
      _ ≤ _ := q1
  calc |∑ i ∈ Finset.Ico 16 24, ((-x)^i / (i.factorial:ℝ)) / (((k+i : ℕ):ℝ)+1)|
      ≤ ∑ i ∈ Finset.Ico 16 24, |((-x)^i / (i.factorial:ℝ)) / (((k+i : ℕ):ℝ)+1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Ico 16 24, (1 / 20922789888000 : ℝ) := Finset.sum_le_sum term
    _ = 8 / 20922789888000 := by simp; norm_num

/-- `moment X k` encloses `J_k(X/Q)` for `0 ≤ X ≤ Q`. -/
theorem moment_mem (X k : ℕ) (hX : X ≤ Q) : mem (KReplay.moment X k) (KMeansClock.moment k ((X:ℝ)/Q)) := by
  have hq := Q_pos
  have hXK : X ≤ K := hX.trans Q_le_K
  have hf := horner_mem X k hXK 16 zero 0 zero_mem
  rw [hornerR_eq] at hf
  simp only [mul_zero, add_zero] at hf
  set S := ∑ i ∈ Finset.range 16, ((-((X:ℝ)/Q))^i / (i.factorial:ℝ)) / (((k+i : ℕ):ℝ)+1)
  -- the rational point
  have x0 : (0:ℚ) ≤ (X:ℚ)/Q := by positivity
  have x1 : (X:ℚ)/Q ≤ 1 := by
    rw [div_le_one (by norm_num [Q])]; exact_mod_cast hX
  have err := moment_error k ((X:ℚ)/Q) x0 x1
  have cast : (((X:ℚ)/Q : ℚ) : ℝ) = (X:ℝ)/Q := by push_cast; ring
  rw [cast] at err
  have poly : ((momentPoly k ((X:ℚ)/Q) : ℚ) : ℝ) =
      ∑ i ∈ Finset.range 24, ((-((X:ℝ)/Q))^i / (i.factorial:ℝ)) / (((k+i : ℕ):ℝ)+1) := by
    simp only [momentPoly]; push_cast; rfl
  have xabs : |(X:ℝ)/Q| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hq]; exact_mod_cast hX
  have tl := tail_small ((X:ℝ)/Q) xabs k
  rw [← poly] at tl
  have ce : (clockError : ℝ) = 1 / 10^23 := by simp [clockError]
  rw [ce] at err
  have d1 := abs_le.mp err
  have d2 := abs_le.mp tl
  set J := KMeansClock.moment k ((X:ℝ)/Q)
  have close1 : J ≤ S + 1 / Q := by
    have : (1:ℝ)/10^23 + 8/20922789888000 ≤ 1/Q := by simp only [Q]; norm_num
    linarith [d1.2, d2.2]
  have close2 : S - 1 / Q ≤ J := by
    have : (1:ℝ)/10^23 + 8/20922789888000 ≤ 1/Q := by simp only [Q]; norm_num
    linarith [d1.1, d2.1]
  unfold mem at hf ⊢
  rw [lo_real, hi_real] at hf ⊢
  simp only [KReplay.moment, Nat.add_eq]
  push_cast
  have e1 : (1/(Q:ℝ)) * Q = 1 := by field_simp
  constructor
  · have := mul_le_mul_of_nonneg_right close2 hq.le
    rw [sub_mul, e1] at this; linarith [hf.1]
  · have := mul_le_mul_of_nonneg_right close1 hq.le
    rw [add_mul, e1] at this; linarith [hf.2]

/-- Interval enclosure of `J_k` over `[xl/Q, xh/Q]`. -/
theorem moment_interval_mem (xl xh k : ℕ) (hl : xl ≤ Q) (hh : xh ≤ Q) {x : ℝ}
    (h1 : (xl:ℝ) ≤ x * Q) (h2 : x * Q ≤ xh) :
    mem ⟨(KReplay.moment xh k).L, (KReplay.moment xl k).H⟩ (KMeansClock.moment k x) := by
  have hq := Q_pos
  have a := moment_mem xh k hh
  have b := moment_mem xl k hl
  have u1 : (xl:ℝ)/Q ≤ x := by rw [div_le_iff₀ hq]; exact h1
  have u2 : x ≤ (xh:ℝ)/Q := by rw [le_div_iff₀ hq]; exact h2
  have m1 := moment_antitone k u1
  have m2 := moment_antitone k u2
  unfold mem at a b ⊢
  simp only [lo, hi] at a b ⊢
  constructor
  · exact a.1.trans (mul_le_mul_of_nonneg_right m2 hq.le)
  · exact (mul_le_mul_of_nonneg_right m1 hq.le).trans b.2

/-- Secant slopes of `J_k` on `[xl/Q, xh/Q]` lie in `[-J_{k+1}(xl), -J_{k+1}(xh)]`. -/
theorem moment_secant_mem (xl xh k : ℕ) (hl : xl ≤ Q) (hh : xh ≤ Q) {u v : ℝ}
    (hu1 : (xl:ℝ) ≤ u * Q) (hu2 : u * Q ≤ xh) (hv1 : (xl:ℝ) ≤ v * Q) (hv2 : v * Q ≤ xh) :
    ∃ s, mem ⟨(KReplay.moment xl (k+1)).H, (KReplay.moment xh (k+1)).L⟩ s ∧
      KMeansClock.moment k u - KMeansClock.moment k v = s * (u - v) := by
  have hq := Q_pos
  have I := @moment_interval_mem xl xh (k+1) hl hh
  have slope_mem (s : ℝ) (y z : ℝ) (hy1 : (xl:ℝ) ≤ y * Q) (hy2 : y * Q ≤ xh)
      (hz1 : (xl:ℝ) ≤ z * Q) (hz2 : z * Q ≤ xh)
      (lo1 : -KMeansClock.moment (k+1) z ≤ s) (hi1 : s ≤ -KMeansClock.moment (k+1) y) :
      mem ⟨(KReplay.moment xl (k+1)).H, (KReplay.moment xh (k+1)).L⟩ s := by
    have Iy := I hy1 hy2
    have Iz := I hz1 hz2
    unfold mem at Iy Iz ⊢
    simp only [lo, hi] at Iy Iz ⊢
    push_cast at Iy Iz ⊢
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right lo1 hq.le]
    · nlinarith [mul_le_mul_of_nonneg_right hi1 hq.le]
  rcases lt_trichotomy u v with lt | eq | gt
  · have d : 0 < v - u := by linarith
    have t1 := KMeansCentered.moment_tangent k v u
    have t2 := KMeansCentered.moment_tangent k u v
    refine ⟨(KMeansClock.moment k v - KMeansClock.moment k u) / (v - u),
      slope_mem _ v u hv1 hv2 hu1 hu2 ?_ ?_, by field_simp; ring⟩
    · rw [le_div_iff₀ d]; linarith
    · rw [div_le_iff₀ d]; linarith
  · subst eq
    obtain ⟨_, _⟩ := I hu1 hu2
    exact ⟨-KMeansClock.moment (k+1) u, slope_mem _ u u hu1 hu2 hu1 hu2 le_rfl le_rfl, by ring⟩
  · have d : 0 < u - v := by linarith
    have t1 := KMeansCentered.moment_tangent k u v
    have t2 := KMeansCentered.moment_tangent k v u
    refine ⟨(KMeansClock.moment k u - KMeansClock.moment k v) / (u - v),
      slope_mem _ u v hu1 hu2 hv1 hv2 ?_ ?_, by field_simp⟩
    · rw [le_div_iff₀ d]; linarith
    · rw [div_le_iff₀ d]; linarith

end
end KReplay
