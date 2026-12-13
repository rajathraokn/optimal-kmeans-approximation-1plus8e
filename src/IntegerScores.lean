import EncodedSearchSize

namespace KMeansHistory
open Computability
open scoped BigOperators

theorem nat_fits_encoding (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  have pos (x : PosNum) : (x : ℕ) < 2 ^ (encodePosNum x).length := by
    induction x <;> simp [encodePosNum,pow_succ] at * <;> omega
  have any (x : Num) : (x : ℕ) < 2 ^ (encodeNum x).length := by
    cases x with
    | zero => decide
    | pos x => exact pos x
  simpa only [encodeNat,Num.to_of_nat] using any (n : Num)

theorem rat_fits_encoding (q : ℚ) :
    q.num.natAbs ≤ 2 ^ (ratWord q).length ∧ q.den ≤ 2 ^ (ratWord q).length := by
  have widths : (encodeNat q.num.natAbs).length ≤ (ratWord q).length ∧
      (encodeNat q.den).length ≤ (ratWord q).length := by
    simp only [ratWord,List.length_cons,List.length_append,frame_length]
    omega
  exact ⟨(nat_fits_encoding _).le.trans (Nat.pow_le_pow_right (by decide) widths.1),
    (nat_fits_encoding _).le.trans (Nat.pow_le_pow_right (by decide) widths.2)⟩

/-- The list induction used in the local gpt-oss proof of the denominator-product bound. -/
theorem den_product_fits (xs : List ℚ) :
    (xs.map Rat.den).prod ≤ 2 ^ (xs.map ratWord).flatten.length := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    simpa only [List.map_cons,List.prod_cons,List.flatten_cons,List.length_append,pow_add] using
      Nat.mul_le_mul (rat_fits_encoding q).2 ih

def MetricInput.cells (I : MetricInput) : List ℚ := I.matrix.flatten
def MetricInput.commonDen (I : MetricInput) : ℕ := (I.cells.map Rat.den).prod

theorem MetricInput.cell_mem (I : MetricInput) (i j : Fin I.n) : I.d i j ∈ I.cells := by
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩

theorem MetricInput.den_positive (I : MetricInput) : 0 < I.commonDen := by
  have positive (xs : List ℚ) : 0 < (xs.map Rat.den).prod := by
    induction xs with
    | nil => decide
    | cons q qs ih => exact Nat.mul_pos q.pos ih
  exact positive I.cells

theorem MetricInput.den_divides (I : MetricInput) (i j : Fin I.n) :
    (I.d i j).den ∣ I.commonDen :=
  List.dvd_prod (List.mem_map_of_mem (I.cell_mem i j))

private theorem encode_flatten (rows : List (List ℚ)) :
    (rows.flatten.map ratWord).flatten = (rows.map rowEncoding).flatten := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp only [List.flatten_cons,List.map_append,List.flatten_append,List.map_cons,ih]
    rfl

theorem MetricInput.payload_length (I : MetricInput) : (I.cells.map ratWord).flatten.length ≤ I.encode.length := by
  rw [MetricInput.cells,encode_flatten,metric_encoding]
  simp only [List.length_append]
  omega

theorem MetricInput.den_bound (I : MetricInput) : I.commonDen ≤ 2 ^ I.encode.length :=
  (den_product_fits I.cells).trans (Nat.pow_le_pow_right (by decide) I.payload_length)

theorem MetricInput.cell_width (I : MetricInput) (i j : Fin I.n) : (ratWord (I.d i j)).length ≤ I.encode.length := by
  apply le_trans _ I.payload_length
  rw [List.length_flatten]
  apply List.le_sum_of_mem
  exact List.mem_map_of_mem (List.mem_map_of_mem (I.cell_mem i j))

def MetricInput.integerDistance (I : MetricInput) (i j : Fin I.n) : ℤ :=
  (I.d i j).num * Int.ofNat (Nat.div I.commonDen (I.d i j).den)

theorem MetricInput.integerDistance_eq (I : MetricInput) (i j : Fin I.n) :
    (I.integerDistance i j : ℚ) = (I.commonDen : ℚ) * I.d i j := by
  let q := I.d i j
  have de : I.commonDen / q.den * q.den = I.commonDen := Nat.div_mul_cancel (I.den_divides i j)
  have scalar : ((I.commonDen / q.den : ℕ) : ℚ) * q.den = I.commonDen := by exact_mod_cast de
  calc
    (I.integerDistance i j : ℚ) = ((I.commonDen / q.den : ℕ) : ℚ) * q.num := by
      change (((q.num * Int.ofNat (I.commonDen / q.den) : ℤ) : ℚ)) = _
      rw [Int.cast_mul]
      change (q.num : ℚ) * ((I.commonDen / q.den : ℕ) : ℚ) = _
      rw [mul_comm]
    _ = (((I.commonDen / q.den : ℕ) : ℚ) * q.den) * q := by
      have num := (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp (Rat.num_div_den q)
      rw [mul_assoc, mul_comm (q.den : ℚ) q, ← num]
    _ = _ := by rw [scalar]

theorem MetricInput.distance_magnitude (I : MetricInput) (i j : Fin I.n) :
    (I.integerDistance i j).natAbs ≤ 2 ^ (2*I.encode.length) := by
  let q := I.d i j
  have num : q.num.natAbs ≤ 2 ^ I.encode.length :=
    (rat_fits_encoding q).1.trans (Nat.pow_le_pow_right (by decide) (I.cell_width i j))
  have fac : I.commonDen / q.den ≤ 2 ^ I.encode.length :=
    (Nat.div_le_self _ _).trans I.den_bound
  calc
    _ = q.num.natAbs * (I.commonDen / q.den) := Int.natAbs_mul _ _
    _ ≤ _ := (Nat.mul_le_mul num fac).trans_eq (by rw [←pow_add]; congr 1; omega)

#print axioms MetricInput.den_bound
end KMeansHistory
