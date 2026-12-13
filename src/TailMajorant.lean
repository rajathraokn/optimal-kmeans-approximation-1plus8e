import Mathlib.Tactic

/-! A rational quadratic majorant for type-zero rows when both radii lie
in the constant tail. Nine Bernstein controls cover all action probabilities.
Each of the 81 pairs obeys the required two-by-two semidefinite test. -/
namespace KMeansTail
open scoped BigOperators
noncomputable section

private structure Control where
  den : ℚ
  a : ℚ
  b : ℚ
  c : ℚ

private def control : Fin 9 → Control := ![
  ⟨1, 4, 2, 1⟩,
  ⟨179/200, 783/179, 679/358, 175/179⟩,
  ⟨7963/10000, 37463/7963, 14100/7963, 7500/7963⟩,
  ⟨7039/10000, 35065/7039, 11375/7039, 6250/7039⟩,
  ⟨3089/5000, 16041/3089, 4400/3089, 2500/3089⟩,
  ⟨269/500, 1432/269, 1275/1076, 375/538⟩,
  ⟨929/2000, 4973/929, 820/929, 500/929⟩,
  ⟨3973/10000, 20883/3973, 1975/3973, 1250/3973⟩,
  ⟨841/2500, 5, 0, 0⟩]

private def K : ℚ := 919/100

private theorem controls_positive : ∀ i : Fin 9, 0 < (control i).den := by
  intro i; fin_cases i <;> norm_num [control]

set_option maxHeartbeats 2000000 in
private theorem controls_psd : ∀ i j : Fin 9,
    0 < K-(control i).a-(control j).c ∧
    ((control i).b+(control j).b)^2 ≤
      (K-(control i).a-(control j).c)*(K-(control i).c-(control j).a) := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [control,K]

private def quad (i : Fin 9) (u z : ℝ) :=
  ((control i).a:ℝ)*u^2+2*((control i).b:ℝ)*u*z+((control i).c:ℝ)*z^2

private theorem pair (i j : Fin 9) (u z : ℝ) :
    quad i u z+quad j z u ≤ 919/100*(u^2+z^2) := by
  let A : ℝ := ((K-(control i).a-(control j).c : ℚ):ℝ)
  let B : ℝ := (((control i).b+(control j).b : ℚ):ℝ)
  let D : ℝ := ((K-(control i).c-(control j).a : ℚ):ℝ)
  obtain ⟨hl,hd⟩ := controls_psd i j
  have ha : 0 < A := by dsimp [A]; exact_mod_cast hl
  have hb : B^2 ≤ A*D := by dsimp [A,B,D]; exact_mod_cast hd
  have form : 0 ≤ A*u^2-2*B*u*z+D*z^2 := by
    apply le_of_not_gt
    intro h
    nlinarith only [mul_neg_of_pos_of_neg ha h,sq_nonneg (A*u-B*z),
      mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg z)]
  dsimp only [A,B,D,K] at form
  push_cast at form
  dsimp [quad]; linarith only [form]

private def basis (q : ℝ) (i : Fin 9) :=
  ((Nat.choose 8 i.val : ℕ):ℝ)*q^i.val*(1-q)^(8-i.val)

private def weight (q : ℝ) (i : Fin 9) := basis q i*(control i).den

private theorem weight_nonneg {q : ℝ} (h : 0 ≤ q) (H : q ≤ 1) (i : Fin 9) : 0 ≤ weight q i := by
  unfold weight basis
  have hp : (0:ℝ) < (control i).den := by exact_mod_cast controls_positive i
  have hh : 0 ≤ 1-q := sub_nonneg.mpr H
  positivity

private theorem denom_identity (q : ℝ) : ∑ i, weight q i = (1-21/50*q)^2 := by
  norm_num [Fin.sum_univ_succ,weight,basis,control,Nat.choose]
  ring

private theorem numerator_identity (q u z : ℝ) :
    ∑ i, weight q i*quad i u z =
      (1-q)*((2-21/50*q)*u+z)^2+5*q*u^2*(1-21/50*q)^2 := by
  norm_num [Fin.sum_univ_succ,weight,basis,control,quad,Nat.choose]
  ring

def majorant (q u z : ℝ) :=
  (1-q)*(u+(u+z)/(1-21/50*q))^2+5*q*u^2

private theorem controlled (q u z : ℝ) (h : 0 ≤ q) (H : q ≤ 1) :
    ∃ i : Fin 9, majorant q u z ≤ quad i u z := by
  obtain ⟨i,_,big⟩ := Finset.univ.exists_max_image (fun k : Fin 9 => quad k u z) Finset.univ_nonempty
  have bound : ∑ j, weight q j*quad j u z ≤ (∑ j,weight q j)*quad i u z := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (big j hj) (weight_nonneg h H j)
  rw [denom_identity,numerator_identity] at bound
  have pos : 0 < 1-21/50*q := by linarith
  refine ⟨i,(le_of_mul_le_mul_right · (sq_pos_of_pos pos)) ?_⟩
  have re : majorant q u z*(1-21/50*q)^2 =
       (1-q)*((2-21/50*q)*u+z)^2+5*q*u^2*(1-21/50*q)^2 := by
    unfold majorant
    rw [show (2-21/50*q)*u+z = u*(1-21/50*q)+(u+z) by ring]
    generalize (1-21/50*q)=v at pos ⊢
    field_simp [pos.ne']
  rw [re,mul_comm (quad i u z)]; exact bound

theorem majorant_pair (q p u z : ℝ) (hq : 0 ≤ q) (hQ : q ≤ 1) (hp : 0 ≤ p) (hP : p ≤ 1) :
    majorant q u z+majorant p z u ≤ 919/100*(u^2+z^2) := by
  obtain ⟨i,hi⟩ := controlled q u z hq hQ
  obtain ⟨j,hj⟩ := controlled p z u hp hP
  exact (add_le_add hi hj).trans (pair i j u z)

#print axioms majorant_pair
end
end KMeansTail
