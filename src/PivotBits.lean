import PivotDenominators

namespace KMeansPivot

theorem gramScaleBound (m r : ℕ) : r.factorial * m^r ≤ 2^(r*(r+m)) := by
  calc
    _ ≤ r^r * m^r := Nat.mul_le_mul_right _ r.factorial_le_pow
    _ ≤ (2^r)^r * (2^m)^r := Nat.mul_le_mul (Nat.pow_le_pow_left r.lt_two_pow_self.le r)
      (Nat.pow_le_pow_left m.lt_two_pow_self.le r)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add]; congr 1; ring

/-- If the supplied moment denominator has at most b+1 bits, the common
denominator of the returned independent weights has polynomial binary width. -/
theorem compress_bit_bound {ι : Type*} [LinearOrder ι] (S : Finset ι) (rows : List (ι → ℤ))
    (binary : ∀ r ∈ rows, ∀ i ∈ S, |r i| ≤ 1) (w : ι → ℚ) (ok : ∀ i ∈ S, 0 ≤ w i)
    (B b : ℕ) (pos : 0 < B) (bits : B ≤ 2^b)
    (data : ∀ r ∈ rows, ∃ z : ℤ, (z : ℚ) = (B : ℚ) * moment S (rationalRow r) w) :
    let R := (compress S (rows.map rationalRow) w ok).val
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(b+2*rows.length^2) ∧
      ∀ i ∈ R.support, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * R.weight i := by
  let R := compress S (rows.map rationalRow) w ok
  let r := R.val.support.card
  let m := rows.length
  have rank : r ≤ m := by simpa [r,m,R] using R.property.1
  obtain ⟨D,hD,cap,integers⟩ := compress_denominator S rows binary w ok B pos data
  refine ⟨D,hD,cap.trans ?_,integers⟩
  change B * r.factorial * m^r ≤ 2^(b+2*m^2)
  rw [Nat.mul_assoc]
  calc
    _ ≤ 2^b * 2^(r*(r+m)) := Nat.mul_le_mul bits (gramScaleBound m r)
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      apply Nat.add_le_add_left
      calc
        r*(r+m) ≤ m*(m+m) := Nat.mul_le_mul rank (Nat.add_le_add_right rank m)
        _ = _ := by ring

#print axioms compress_bit_bound
end KMeansPivot
