import PivotBits

namespace KMeansPivot
open Matrix
open private KMeansPivot.rat KMeansPivot.rat_mul KMeansPivot.rat_vec from PivotDenominators
open scoped BigOperators

private theorem bounded_dot {m : Type*} [Fintype m] (K : ℕ) (x y : m → ℤ)
    (hx : ∀ i, |x i| ≤ (K:ℤ)) (hy : ∀ i, |y i| ≤ (K:ℤ)) :
    |x ⬝ᵥ y| ≤ ((Fintype.card m*K^2:ℕ):ℤ) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : m, ((K:ℤ)*K) := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hx i) (hy i) (abs_nonneg _) (Int.natCast_nonneg _)
    _ = _ := by simp [pow_two]

/-- Common denominator and numerator bounds for a rectangular integer system. -/
theorem gram_solution_bounded {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (K : ℕ) (A : Matrix m n ℤ) (binary : ∀ i j, |A i j| ≤ (K:ℤ)) (u : m → ℤ)
    (ub : ∀ i, |u i| ≤ (K:ℤ))
    (ind : ∀ v : n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ v = 0 → v = 0)
    (x : n → ℚ) (sol : A.map (Int.castRingHom ℚ) *ᵥ x = fun i => (u i:ℚ)) :
    let H := (Fintype.card n).factorial * (Fintype.card m*K^2)^(Fintype.card n)
    let D := (A.transpose * A).det.natAbs
    0 < D ∧ D ≤ H ∧ ∀ j, ∃ z : ℤ, |z| ≤ (H:ℤ) ∧ (z:ℚ) = D*x j := by
  classical
  let G := A.transpose * A
  let q := A.transpose *ᵥ u
  let m₀ := Fintype.card m*K^2
  have g : KMeansPivot.rat G = (KMeansPivot.rat A).transpose * KMeansPivot.rat A :=
    KMeansPivot.rat_mul A.transpose A
  have inj : Function.Injective (KMeansPivot.rat G).mulVec := by
    intro v w eq
    apply sub_eq_zero.mp
    apply ind
    apply ((KMeansPivot.rat A).conjTranspose_mul_self_mulVec_eq_zero _).mp
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← g, Matrix.mulVec_sub, eq, sub_self]
  have detQ := ((KMeansPivot.rat G).isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero
  have det : G.det ≠ 0 := by
    intro e
    apply detQ
    exact (Int.cast_det (R := ℚ) G).symm.trans (by simp [e])
  have gx : KMeansPivot.rat G *ᵥ x = fun i => (q i:ℚ) := by
    rw [g, ← Matrix.mulVec_mulVec, sol]
    exact (KMeansPivot.rat_vec A.transpose u).symm
  have numer : (fun i => (G.cramer q i:ℚ)) = (G.det:ℚ) • x := by
    apply inj
    rw [← KMeansPivot.rat_vec, Matrix.mulVec_cramer, Matrix.mulVec_smul, gx]
    ext i
    simp [Pi.smul_apply]
  have qb (i) : |q i| ≤ (m₀:ℤ) := bounded_dot K (fun j => A j i) u (fun j => binary j i) ub
  have gb (i j) : |G i j| ≤ (m₀:ℤ) :=
    bounded_dot K (fun t => A t i) (fun t => A t j) (fun t => binary t i) (fun t => binary t j)
  let H := (Fintype.card n).factorial * m₀^(Fintype.card n)
  have bound : |G.det| ≤ (H:ℤ) := by
    exact_mod_cast det_abs_bound G m₀ (gb)
  refine ⟨Int.natAbs_pos.mpr det, ?_, ?_⟩
  · rw [Int.abs_eq_natAbs] at bound
    exact_mod_cast bound
  · intro j
    have cols (i k) : |(G.updateCol j q) i k| ≤ (m₀:ℤ) := by
      by_cases e : k = j
      · subst k; simpa using qb i
      · simpa [Matrix.updateCol_ne e] using gb i k
    have nb : |G.cramer q j| ≤ (H:ℤ) := by
      rw [Matrix.cramer_apply]
      exact_mod_cast det_abs_bound _ m₀ cols
    refine ⟨G.det.sign * G.cramer q j, ?_, ?_⟩
    · have unit : |G.det.sign| = 1 := by
        rcases lt_or_gt_of_ne det with lt | gt
        · simp [Int.sign_eq_neg_one_of_neg lt]
        · simp [Int.sign_eq_one_of_pos gt]
      rw [abs_mul, unit, one_mul]
      exact nb
    · have sign : (G.det.sign:ℚ)*G.det = G.det.natAbs := by
        simpa only [Int.cast_mul,Int.cast_natCast] using
          congrArg (fun z : ℤ => (z:ℚ)) (Int.sign_mul_self_eq_natAbs G.det)
      rw [Int.cast_mul, congrFun numer j, Pi.smul_apply, smul_eq_mul, ← mul_assoc, sign]

/-- Solve an independent column system with unit-bounded integer entries and
right-hand side. Every numerator, including that of a boundary pivot, and the
shared positive denominator satisfy the same determinant bound. -/
theorem gram_solution_fixed_bounds {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (binary : ∀ i j, |A i j| ≤ 1) (u : m → ℤ)
    (ub : ∀ i, |u i| ≤ 1)
    (ind : ∀ v : n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ v = 0 → v = 0)
    (x : n → ℚ) (sol : A.map (Int.castRingHom ℚ) *ᵥ x = fun i => (u i:ℚ)) :
    let H := (Fintype.card n).factorial * (Fintype.card m)^(Fintype.card n)
    let D := (A.transpose * A).det.natAbs
    0 < D ∧ D ≤ H ∧ ∀ j, ∃ z : ℤ, |z| ≤ (H:ℤ) ∧ (z:ℚ) = D*x j := by
  simpa only [one_pow,mul_one] using gram_solution_bounded 1 A binary u ub ind x sol

/-- The shared denominator of a solution with a unit-bounded right-hand side. -/
theorem gram_solution_bounds {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (binary : ∀ i j, |A i j| ≤ 1) (u : m → ℤ)
    (ub : ∀ i, |u i| ≤ 1)
    (ind : ∀ v : n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ v = 0 → v = 0)
    (x : n → ℚ) (sol : A.map (Int.castRingHom ℚ) *ᵥ x = fun i => (u i:ℚ)) :
    let H := (Fintype.card n).factorial * (Fintype.card m)^(Fintype.card n)
    ∃ D : ℕ, 0 < D ∧ D ≤ H ∧ ∀ j, ∃ z : ℤ, |z| ≤ (H:ℤ) ∧ (z:ℚ) = D*x j := by
  obtain ⟨pos,cap,integers⟩ := gram_solution_fixed_bounds A binary u ub ind x sol
  exact ⟨_,pos,cap,integers⟩

#print axioms gram_solution_fixed_bounds
#print axioms gram_solution_bounds
end KMeansPivot
