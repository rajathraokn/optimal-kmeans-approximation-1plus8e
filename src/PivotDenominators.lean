import PivotCompression
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Star

namespace KMeansPivot
open Matrix
open scoped BigOperators
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A permutation expansion bound suffices for polynomial bit lengths. -/
theorem det_abs_bound (G : Matrix n n ℤ) (M : ℕ) (bound : ∀ i j, |G i j| ≤ M) :
    |G.det| ≤ (Fintype.card n).factorial * (M : ℤ)^(Fintype.card n) := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _s : Equiv.Perm n, (M : ℤ)^Fintype.card n := by
      apply Finset.sum_le_sum
      intro s _
      rw [abs_mul]
      change |(Equiv.Perm.sign s : ℤ)| * _ ≤ _
      rw [Equiv.Perm.sign_abs, one_mul, Finset.abs_prod]
      simpa using Finset.prod_le_prod₀ (fun i (_ : i ∈ Finset.univ) => abs_nonneg (G (s i) i))
        (fun i _ => bound (s i) i)
    _ = _ := by simp [Fintype.card_perm]

private abbrev rat (A : Matrix m n ℤ) : Matrix m n ℚ := A.map (Int.castRingHom ℚ)

omit [Fintype m] [DecidableEq n] in
private theorem rat_mul (M : Matrix m n ℤ) {o : Type*} (N : Matrix n o ℤ) :
    rat (M * N) = rat M * rat N :=
  funext fun i => funext fun j => (Int.castRingHom ℚ).map_matrix_mul M N i j

omit [Fintype m] [DecidableEq n] in
private theorem rat_vec (A : Matrix m n ℤ) (b : n → ℤ) :
    (fun i => ((A *ᵥ b) i : ℚ)) = rat A *ᵥ (fun j => (b j : ℚ)) :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec A b i

omit [DecidableEq n] [Fintype n] in
theorem gram_entry_bound (A : Matrix m n ℤ) (binary : ∀ i j, |A i j| ≤ 1) (i j : n) :
    |(A.transpose * A) i j| ≤ (Fintype.card m : ℤ) := by
  rw [Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : m, (1 : ℤ) := Finset.sum_le_sum fun a _ => by
      rw [abs_mul]
      simpa using mul_le_mul (binary a i) (binary a j) (abs_nonneg _) (by norm_num : (0:ℤ) ≤ 1)
    _ = _ := by simp

/-- An independent support of a zero-one moment system has one common
denominator bounded solely by the feature count, the support size, and the
denominator of the target moments. This also covers empty supports. -/
theorem gram_denominator (A : Matrix m n ℤ) (binary : ∀ i j, |A i j| ≤ 1)
    (ind : ∀ v : n → ℚ, rat A *ᵥ v = 0 → v = 0)
    (w : n → ℚ) (B : ℕ) (pos : 0 < B) (b : m → ℤ)
    (moments : rat A *ᵥ ((B : ℚ) • w) = fun i => (b i : ℚ)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ B * (Fintype.card n).factorial * (Fintype.card m)^(Fintype.card n) ∧
      ∀ i, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * w i := by
  classical
  let G := A.transpose * A
  let x := (B : ℚ) • w
  have g : rat G = (rat A).transpose * rat A := rat_mul A.transpose A
  have hz : ∀ v : n → ℚ, rat G *ᵥ v = 0 → v = 0 := by
    intro v hv
    apply ind v
    apply ((rat A).conjTranspose_mul_self_mulVec_eq_zero v).mp
    simpa only [g, Matrix.conjTranspose_eq_transpose_of_trivial] using hv
  have inj : Function.Injective (rat G).mulVec := by
    intro v u h
    apply sub_eq_zero.mp
    apply hz
    rw [Matrix.mulVec_sub,h,sub_self]
  have detQ := ((rat G).isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero
  have detN : G.det ≠ 0 := by
    intro e
    apply detQ
    exact (Int.cast_det (R := ℚ) G).symm.trans (by simp [e])
  let q := A.transpose *ᵥ b
  have gx : rat G *ᵥ x = fun i => (q i : ℚ) := by
    rw [g, ← Matrix.mulVec_mulVec, show rat A *ᵥ x = _ from moments]
    exact (rat_vec A.transpose b).symm
  have adj : rat G.adjugate * rat G = (G.det : ℚ) • (1 : Matrix n n ℚ) := by
    rw [← rat_mul, Matrix.adjugate_mul]
    ext i j
    change ((G.det • ((1 : Matrix n n ℤ) i j) : ℤ) : ℚ) = (G.det : ℚ) * ((1 : Matrix n n ℚ) i j)
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  have value (i : n) : (((G.adjugate *ᵥ q) i : ℤ) : ℚ) = (G.det : ℚ) * x i := by
    calc
      _ = (rat G.adjugate *ᵥ fun j => (q j : ℚ)) i := congrFun (rat_vec G.adjugate q) i
      _ = _ := by
        rw [← gx, Matrix.mulVec_mulVec x (rat G.adjugate) (rat G), adj,
          Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl
  have cap := det_abs_bound G (Fintype.card m) (gram_entry_bound A binary)
  have size : G.det.natAbs ≤ (Fintype.card n).factorial * (Fintype.card m)^(Fintype.card n) := by
    rw [Int.abs_eq_natAbs] at cap
    exact_mod_cast cap
  refine ⟨B * G.det.natAbs, Nat.mul_pos pos (Int.natAbs_pos.mpr detN),
    (Nat.mul_le_mul_left B size).trans_eq (by ring), ?_⟩
  intro i
  refine ⟨G.det.sign * (G.adjugate *ᵥ q) i, ?_⟩
  have sign : (G.det.sign : ℚ) * G.det = G.det.natAbs := by
    simpa only [Int.cast_mul,Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.sign_mul_self_eq_natAbs G.det)
  rw [Int.cast_mul, value, Nat.cast_mul]
  change _ * (_ * ((B : ℚ) * w i)) = _
  rw [← mul_assoc, sign]
  ring

section Support
variable {ι : Type*} [LinearOrder ι]

def rationalRow (r : ι → ℤ) (i : ι) : ℚ := r i

/-- Apply the determinant bound to the exact weights returned by the
executable compressor, using the original moments as its right-hand side. -/
theorem compress_denominator (S : Finset ι) (rows : List (ι → ℤ))
    (binary : ∀ r ∈ rows, ∀ i ∈ S, |r i| ≤ 1) (w : ι → ℚ) (ok : ∀ i ∈ S, 0 ≤ w i)
    (B : ℕ) (pos : 0 < B)
    (data : ∀ r ∈ rows, ∃ z : ℤ, (z : ℚ) = (B : ℚ) * moment S (rationalRow r) w) :
    let R := (compress S (rows.map rationalRow) w ok).val
    ∃ D : ℕ, 0 < D ∧ D ≤ B * R.support.card.factorial * rows.length ^ R.support.card ∧
      ∀ i ∈ R.support, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * R.weight i := by
  let Z := compress S (rows.map rationalRow) w ok
  let T := Z.val.support
  let A : Matrix (Fin rows.length) T ℤ := fun i j => rows.get i j.val
  let weight (i : T) := Z.val.weight i.val
  let rhs (r : Fin rows.length) := (data _ (List.get_mem rows r)).choose
  have as_sum (r : ι → ℤ) (f : ι → ℚ) :
      moment T (rationalRow r) f = ∑ i : T, (r i : ℚ) * f i := by
    exact (Finset.sum_attach T (fun i => (r i : ℚ) * f i)).symm
  have ind (v : T → ℚ) (hv : rat A *ᵥ v = 0) : v = 0 := by
    let fn (i : ι) := if hi : i ∈ T then v ⟨i,hi⟩ else 0
    have zero := Z.property.2 fn (by
      intro a ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, ri⟩ := List.get_of_mem hr
      rw [as_sum]
      have raw := congrFun hv i
      change ∑ j : T, ((rows.get i j.val : ℤ) : ℚ) * v j = 0 at raw
      simpa only [ri,fn,dif_pos (Subtype.property _)] using raw)
    funext j
    simpa only [fn,dif_pos j.property,Pi.zero_apply] using zero j.val j.property
  have matchData : rat A *ᵥ ((B : ℚ) • weight) = fun i => (rhs i : ℚ) := by
    funext i
    rw [Matrix.mulVec_smul]
    have eq := Z.val.preserves (rationalRow (rows.get i)) (List.mem_map_of_mem (List.get_mem rows i))
    have rhs_eq := (data _ (List.get_mem rows i)).choose_spec
    change (B : ℚ) * ((rat A *ᵥ weight) i) = _
    rw [show (rat A *ᵥ weight) i = moment T (rationalRow (rows.get i)) Z.val.weight from
      (as_sum (rows.get i) Z.val.weight).symm, eq]
    exact rhs_eq.symm
  obtain ⟨D,hD,cap,integers⟩ := gram_denominator A
    (fun i j => binary _ (List.get_mem rows i) _ (Z.val.subset j.property)) ind weight B pos rhs matchData
  refine ⟨D,hD,?_,fun i hi => integers ⟨i,hi⟩⟩
  simpa only [Fintype.card_fin,Fintype.card_coe] using cap

end Support
#print axioms gram_denominator
#print axioms compress_denominator
end KMeansPivot
