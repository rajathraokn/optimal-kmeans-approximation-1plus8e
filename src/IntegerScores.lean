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

def MetricInput.integerScore (I : MetricInput) (S : Finset (Fin I.n)) : ℤ :=
  if h : S.Nonempty then
    ∑ i ∈ I.clients, ((S.image (I.integerDistance i)).min' (h.image _))^2
  else 0

theorem MetricInput.integerScore_eq (I : MetricInput) (S : Finset (Fin I.n)) :
    (I.integerScore S : ℚ) = (I.commonDen : ℚ)^2 * rationalCost I.d I.clients S := by
  by_cases h : S.Nonempty
  · have one (j : Fin I.n) : (((S.image (I.integerDistance j)).min' (h.image _) : ℤ) : ℚ)
        = (I.commonDen : ℚ) * (S.image (I.d j)).min' (h.image _) := by
      obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image (I.d j)) (h.image _))
      obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image (I.integerDistance j)) (h.image _))
      apply le_antisymm
      · rw [← ea, ← I.integerDistance_eq]
        exact_mod_cast Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)
      · rw [← eb,I.integerDistance_eq]
        exact mul_le_mul_of_nonneg_left (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb)) (by positivity)
    simp only [integerScore,rationalCost,dite_eq_left h,Int.cast_sum,Int.cast_pow,one,Finset.mul_sum,mul_pow]
  · simp [integerScore,rationalCost,h]

theorem MetricInput.score_order (I : MetricInput) (S T : Finset (Fin I.n)) :
    I.integerScore S ≤ I.integerScore T ↔ rationalCost I.d I.clients S ≤ rationalCost I.d I.clients T := by
  have dp : 0 < (I.commonDen : ℚ) := by exact_mod_cast I.den_positive
  have cast : I.integerScore S ≤ I.integerScore T ↔ (I.integerScore S : ℚ) ≤ I.integerScore T := Int.cast_le.symm
  rw [cast, I.integerScore_eq, I.integerScore_eq, mul_le_mul_iff_right₀ (sq_pos_of_pos dp)]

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

theorem MetricInput.score_magnitude (I : MetricInput) (S : Finset (Fin I.n)) :
    (I.integerScore S).natAbs ≤ I.n * 2 ^ (4*I.encode.length) := by
  by_cases hs : S.Nonempty
  · have row (j : Fin I.n) : |((S.image (I.integerDistance j)).min' (hs.image _))^2| ≤
        (2 : ℤ)^(4*I.encode.length) := by
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image (I.integerDistance j)) (hs.image _))
      rw [←e, abs_pow, Int.abs_eq_natAbs]
      have h := Nat.pow_le_pow_left (I.distance_magnitude j i) 2
      have ex : 4*I.encode.length = (2*I.encode.length)*2 := by omega
      rw [ex,pow_mul]
      exact_mod_cast h
    have z : |I.integerScore S| ≤ (I.n : ℤ) * 2^(4*I.encode.length) := by
      rw [integerScore,dite_eq_left hs]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _j ∈ I.clients, (2:ℤ)^(4*I.encode.length) := Finset.sum_le_sum (fun j _ => row j)
        _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (show I.clients.card ≤ I.n by simpa using Finset.card_le_univ I.clients)
    rw [Int.abs_eq_natAbs] at z
    exact_mod_cast z
  · simp [integerScore,hs]

/-- Integer comparison with the same tie order as the rational leaf scan. -/
def chooseInteger (price : X → ℤ) : List X → Option X
  | [] => none
  | a :: xs => match chooseInteger price xs with
    | none => some a
    | some b => if price a ≤ price b then some a else some b

theorem MetricInput.chooseInteger_eq (I : MetricInput) (candidates : List (Finset (Fin I.n))) :
    chooseInteger I.integerScore candidates = cheapest (rationalCost I.d I.clients) candidates := by
  induction candidates with
  | nil => rfl
  | cons a xs ih =>
    simp only [chooseInteger,cheapest,ih]
    cases cheapest (rationalCost I.d I.clients) xs with
    | none => rfl
    | some b => simp only [I.score_order]

#print axioms MetricInput.score_magnitude
#print axioms MetricInput.chooseInteger_eq
#print axioms MetricInput.den_bound
#print axioms MetricInput.integerScore_eq
#print axioms MetricInput.score_order
end KMeansHistory
