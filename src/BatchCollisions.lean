import Mathlib.Tactic

/-! Marginal and collision calculation for the no-forced-touch branch of (19).
I/O scores are signed real numbers. All event probabilities can be read from
the finite conditional support. -/
namespace KMeansPhysicalBatch
open scoped BigOperators

private theorem score_charge {e : Type*} [DecidableEq e] (A : Finset e) (score : e → ℝ)
    (H Δ : ℝ) (Hpos : 0 ≤ H) (Δup : Δ ≤ H) (scores : ∀ i ∈ A, -H ≤ score i)
    (empty : A=∅ → Δ ≤ 0) (single : ∀ i, A={i} → Δ ≤ score i) :
    Δ ≤ (∑ i ∈ A, score i) + (3/2 : ℝ)*H*(A.card : ℝ)*((A.card : ℝ)-1) := by
  by_cases z : A.card=0
  · have eq := Finset.card_eq_zero.mp z
    simpa [eq] using empty eq
  by_cases one : A.card=1
  · obtain ⟨i,eq⟩ := Finset.card_eq_one.mp one
    simpa [eq] using single i eq
  have twoN : 2 ≤ A.card := by omega
  have two : (2:ℝ) ≤ A.card := by exact_mod_cast twoN
  have sum := Finset.sum_le_sum scores
  simp only [Finset.sum_const, nsmul_eq_mul] at sum
  have charge : 0 ≤ ((A.card : ℝ)-2)*(3*(A.card : ℝ)+1) := mul_nonneg (sub_nonneg.mpr two) (by positivity)
  nlinarith only [Δup,sum,mul_nonneg Hpos charge]

private theorem pair_count {e : Type*} [Fintype e] [DecidableEq e] (A : Finset e) :
    (A.card : ℝ)*((A.card : ℝ)-1) =
      ∑ i, ∑ j, if i∈A ∧ j∈A ∧ i ≠ j then (1:ℝ) else 0 := by
  classical
  have inner i : (∑ j, if i∈A ∧ j∈A ∧ i ≠ j then (1:ℝ) else 0) =
      (if i∈A then (A.card : ℝ)-1 else 0) := by
    by_cases h : i∈A
    · simp only [h,true_and,if_true]
      have cond j : (j∈A ∧ i≠j) ↔ j∈A.erase i := by
        simp only [Finset.mem_erase]; tauto
      simp_rw [cond]
      have one : (1:ℕ) ≤ A.card := Finset.card_pos.mpr ⟨i,h⟩
      rw [← Finset.sum_filter, show Finset.univ.filter (fun j => j ∈ A.erase i) = A.erase i by ext; simp]
      simp [Finset.card_erase_of_mem h,Nat.cast_sub one]
    · simp [h]
  simp_rw [inner]
  simp; ring

/-- The expected batch increment is controlled by one-action scores at
the reference marginal α, the marginal errors, and the sum of distinct
ordered pair probabilities. The corresponding unordered-pair factor is 3H. -/
theorem expected_collisions {ω e : Type*} [Fintype ω] [Fintype e] [DecidableEq e]
    (p : ω → ℝ) (A : ω → Finset e) (Δ : ω → ℝ) (score : e → ℝ) (α H : ℝ)
    (pnonneg : ∀ w, 0 ≤ p w) (Hpos : 0 ≤ H) (up : ∀ w, Δ w ≤ H)
    (scores : ∀ i, |score i| ≤ H) (empty : ∀ w, A w=∅ → Δ w ≤ 0)
    (single : ∀ w i, A w={i} → Δ w ≤ score i) :
    let marginal i := ∑ w, if i∈A w then p w else 0
    let twicePairs := ∑ i, ∑ j, ∑ w, if i∈A w ∧ j∈A w ∧ i≠j then p w else 0
    (∑ w, p w*Δ w) ≤ α*(∑ i, score i) + H*(∑ i, |marginal i-α|) + (3/2 : ℝ)*H*twicePairs := by
  classical
  let marginal i := ∑ w, if i∈A w then p w else 0
  let k := (3/2 : ℝ)*H
  have h := Finset.sum_le_sum (s := Finset.univ) (fun w _ => mul_le_mul_of_nonneg_left
    (score_charge (A w) score H (Δ w) Hpos (up w) (fun i _ => (abs_le.mp (scores i)).1)
      (empty w) (single w)) (pnonneg w))
  simp only [mul_add,Finset.sum_add_distrib] at h
  have score_eq : (∑ w, p w*∑ i ∈ A w, score i) = ∑ i, marginal i*score i := by
    have form w : p w*(∑ i ∈ A w, score i) = ∑ i, (if i∈A w then p w else 0)*score i := by
      simp only [ite_mul,zero_mul, ← Finset.sum_filter, Finset.mul_sum]
      rw [show Finset.univ.filter (fun i => i ∈ A w) = A w by ext; simp]
    simp_rw [form]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
  have pair_eq : (∑ w, p w*(3/2 * H * ((A w).card : ℝ) * (((A w).card : ℝ)-1))) =
      k * ∑ i, ∑ j, ∑ w, if i∈A w ∧ j∈A w ∧ i≠j then p w else 0 := by
    calc
      _ = ∑ w, k*(p w*((A w).card*((A w).card-1:ℝ))) :=
          Finset.sum_congr rfl fun _ _ => by dsimp [k]; ring
      _ = k * ∑ w, ∑ i, ∑ j, if i∈A w ∧ j∈A w ∧ i≠j then p w else 0 := by
        rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro w _
        rw [pair_count]; simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
      _ = _ := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have err i : marginal i*score i ≤ α*score i + H*|marginal i-α| := by
    have prod := mul_le_mul_of_nonneg_left (scores i) (abs_nonneg (marginal i-α))
    have ab := le_abs_self ((marginal i-α)*score i)
    rw [abs_mul] at ab
    nlinarith only [prod,ab]
  have sumErr := Finset.sum_le_sum (s := Finset.univ) (fun i _ => err i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at sumErr
  rw [score_eq,pair_eq] at h
  exact h.trans (add_le_add_left sumErr _)

#print axioms expected_collisions
end KMeansPhysicalBatch
