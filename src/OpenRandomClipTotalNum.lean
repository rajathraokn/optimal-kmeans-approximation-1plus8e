import ClippedRadius
namespace KMeansTargetLaw
open scoped BigOperators Classical
noncomputable section

/-- Numerator of the sum of clipped marginals from its denominator width. -/
theorem random_clip_total_num {X : Type*} (F : Finset X) (d : X → ℚ) (τ v : ℚ) (b : ℕ)
    (h : (incomingTotal F d τ v).den ≤ 2^b) :
    (incomingTotal F d τ v).num.natAbs ≤ 2^(b+F.card) :=
  by
    let q := incomingTotal F d τ v
    have qpos : 0 ≤ q := Finset.sum_nonneg (fun i _ => (clip_range τ (d i) v).1)
    have qcap : q ≤ (F.card : ℚ) := calc
      q ≤ ∑ _i ∈ F, (1:ℚ) := Finset.sum_le_sum (fun i _ => (clip_range τ (d i) v).2)
      _ = _ := by simp
    have denpos : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
    have idn := (div_eq_iff (ne_of_gt denpos)).mp q.num_div_den
    have imax : (q.num : ℚ) ≤ F.card*(q.den:ℚ) :=
      idn.le.trans (mul_le_mul_of_nonneg_right qcap denpos.le)
    have bound : q.num ≤ (F.card:ℤ)*(q.den:ℤ) := by exact_mod_cast imax
    have absEq := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr qpos)
    rw [← absEq] at bound
    have nbound : q.num.natAbs ≤ F.card*q.den := by exact_mod_cast bound
    have count (n : ℕ) : n ≤ 2^n := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ]
        have positive : 1 ≤ 2^n := Nat.one_le_two_pow
        omega
    change q.num.natAbs ≤ _
    rw [pow_add]
    have work := Nat.mul_le_mul (count F.card) h
    apply nbound.trans
    change F.card*q.den ≤ 2^b*2^F.card
    simpa [Nat.mul_comm] using work
#print axioms random_clip_total_num
end
end KMeansTargetLaw
