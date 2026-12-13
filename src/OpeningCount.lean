import Mathlib.Tactic

/-! Product-law variance and count estimates for (25)–(28). A trigger
inserts its index into the set of selected actions. -/
namespace KMeansOpeningCount

variable {E : Type*} [DecidableEq E]

/-- Expectation under an independent list of Bernoulli triggers. -/
def avg (p : E → ℝ) (f : Finset E → ℝ) : List E → Finset E → ℝ
  | [], s => f s
  | e :: es, s => (1 - p e)*avg p f es s + p e*avg p f es (insert e s)

/-- Sum of the variance allowances of the individual coordinates. -/
def allowance (p L : E → ℝ) : List E → ℝ
  | [] => 0
  | e :: es => p e*(1-p e)*(L e)^2 + allowance p L es

private theorem abs_mix (p u v K : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : |u| ≤ K) (hv : |v| ≤ K) : |(1-p)*u+p*v| ≤ K := by
  calc
    _ ≤ |(1-p)*u| + |p*v| := abs_add_le _ _
    _ = (1-p)*|u| + p*|v| := by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp'), abs_of_nonneg hp]
    _ ≤ (1-p)*K + p*K := add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left hv hp)
    _ = K := by ring

private theorem avg_flip (p L : E → ℝ) (f : Finset E → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hf : ∀ i s, |f (insert i s) - f s| ≤ L i) (i : E) (es : List E) (s : Finset E) :
    |avg p f es (insert i s) - avg p f es s| ≤ L i := by
  induction es generalizing s with
  | nil => exact hf i s
  | cons e es ih =>
    simp only [avg]
    rw [Finset.insert_comm e i s]
    convert abs_mix (p e) _ _ _ (hp e).1 (hp e).2 (ih s) (ih (insert e s)) using 1
    ring_nf

/-- Bernoulli bounded differences with the variance factor p(1-p).
The proof uses the law of total variance for each binary split. -/
theorem rare_trigger_variance (p L : E → ℝ) (f : Finset E → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hf : ∀ i s, |f (insert i s) - f s| ≤ L i)
    (es : List E) (s : Finset E) :
    avg p (fun t => (f t)^2) es s - (avg p f es s)^2 ≤ allowance p L es := by
  induction es generalizing s with
  | nil => simp [avg, allowance]
  | cons e es ih =>
    let u := avg p f es s
    let v := avg p f es (insert e s)
    have hdiff : |v-u| ≤ L e := avg_flip p L f hp hf e es s
    have hs : (v-u)^2 ≤ (L e)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (v-u)) hdiff 2
    have hl := mul_le_mul_of_nonneg_left (ih s) (sub_nonneg.mpr (hp e).2)
    have hr := mul_le_mul_of_nonneg_left (ih (insert e s)) (hp e).1
    have hb := mul_le_mul_of_nonneg_left hs (mul_nonneg (hp e).1 (sub_nonneg.mpr (hp e).2))
    simp only [avg, allowance]
    dsimp [u,v] at hb
    nlinarith only [hl,hr,hb]

open scoped BigOperators

/-- Symmetric intersections are counted once. The diagonal is zero. -/
noncomputable def score (a m : E → ℝ) (w : E → E → ℝ) (s : Finset E) : ℝ :=
  (∑ e ∈ s, (a e - m e)) + (∑ e ∈ s, ∑ j ∈ s, w e j)/2

theorem score_insert (a m : E → ℝ) (w : E → E → ℝ)
    (sym : ∀ e f, w e f = w f e) (diag : ∀ e, w e e = 0)
    (s : Finset E) (e : E) (he : e ∉ s) :
    score a m w (insert e s) - score a m w s = a e-m e + ∑ j ∈ s, w e j := by
  classical
  simp only [score, Finset.sum_insert he, diag, zero_add, Finset.sum_add_distrib]
  have sw : (∑ j ∈ s, w j e) = ∑ j ∈ s, w e j :=
    Finset.sum_congr rfl fun j _ => sym j e
  rw [sw]
  ring

/-- Local gpt-oss 20B proof after feedback on the signs in its initial attempt. -/
theorem flip_bound (Δ a m overlaps : ℝ) (hd : 1 ≤ Δ) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (ho : 0 ≤ overlaps) (hmax : overlaps ≤ (Δ-1)*m) :
    |a-m+overlaps| ≤ Δ*(a+m) := by
  apply abs_le.mpr
  constructor
  · nlinarith [hd, ha, hm, ho, hmax, mul_nonneg (sub_nonneg.mpr hd) ha, mul_nonneg (sub_nonneg.mpr hd) hm]
  · nlinarith [hd, ha, hm, ho, hmax, mul_nonneg (sub_nonneg.mpr hd) ha, mul_nonneg (sub_nonneg.mpr hd) hm]

/-- Variance of the actual quadratic overlap statistic. The last premise
bounds the incidence of other events on one erased set. -/
theorem score_variance (p a m : E → ℝ) (w : E → E → ℝ) (Δ : ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (hd : 1 ≤ Δ)
    (ha : ∀ e, 0 ≤ a e) (hm : ∀ e, 0 ≤ m e)
    (hw : ∀ e f, 0 ≤ w e f) (sym : ∀ e f, w e f = w f e) (diag : ∀ e, w e e = 0)
    (degree : ∀ e (s : Finset E), e ∉ s → (∑ j ∈ s, w e j) ≤ (Δ-1)*m e)
    (es : List E) :
    avg p (fun t => (score a m w t)^2) es ∅ - (avg p (score a m w) es ∅)^2 ≤
      allowance p (fun e => Δ*(a e+m e)) es := by
  apply rare_trigger_variance _ _ _ hp
  intro e s
  by_cases h : e ∈ s
  · rw [Finset.insert_eq_of_mem h, sub_self, abs_zero]
    exact mul_nonneg (by linarith) (add_nonneg (ha e) (hm e))
  · rw [score_insert a m w sym diag s e h]
    exact flip_bound Δ _ _ _ hd (ha e) (hm e) (Finset.sum_nonneg fun j _ => hw e j) (degree e s h)

/-- Double-count the intersections incident to one action. Each point in its
erasure set can belong to at most Δ-1 other erasure sets, even after chunking. -/
theorem incident_sum [Fintype E] {X : Type*} [DecidableEq X]
    (out : E → Finset X) (Δ : ℕ) (g : ℝ) (hg : 0 ≤ g)
    (degree : ∀ t, (Finset.univ.filter (fun j => t ∈ out j)).card ≤ Δ)
    (e : E) (s : Finset E) (he : e ∉ s) :
    (∑ j ∈ s, g*((out e ∩ out j).card : ℝ)) ≤ ((Δ : ℝ)-1)*(g*(out e).card) := by
  classical
  have pointwise (t : X) (ht : t ∈ out e) :
      (∑ j ∈ s, if t ∈ out j then (1:ℝ) else 0) ≤ (Δ:ℝ)-1 := by
    let H := Finset.univ.filter (fun j => t ∈ out j)
    have hsub : insert e (s.filter (fun j => t ∈ out j)) ⊆ H := by
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · simpa [H, h] using ht
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
    have hex : e ∉ s.filter (fun j => t ∈ out j) := by simp [he]
    have hn := (Finset.card_le_card hsub).trans (degree t)
    rw [Finset.card_insert_of_notMem hex] at hn
    have hv : ((s.filter (fun j => t ∈ out j)).card : ℝ) + 1 ≤ Δ := by exact_mod_cast hn
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith only [hv]
  have rewrite_card (j : E) :
      ((out e ∩ out j).card : ℝ) = ∑ t ∈ out e, if t ∈ out j then 1 else 0 := by
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
  calc
    _ = g * ∑ t ∈ out e, ∑ j ∈ s, if t ∈ out j then (1:ℝ) else 0 := by
      simp only [rewrite_card, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ g * ∑ _t ∈ out e, ((Δ:ℝ)-1) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum pointwise) hg
    _ = _ := by simp; ring

/-- Chebyshev on an explicit finite support. Its application only requires
the mean and the variance, so a branchwise degree-four compression suffices. -/
theorem positive_mass {Ω : Type*} [DecidableEq Ω] (states : Finset Ω)
    (w z : Ω → ℝ) (mean r : ℝ) (hw : ∀ s ∈ states, 0 ≤ w s)
    (hr : 0 < r) (hmean : mean ≤ -r) :
    (∑ s ∈ states.filter (fun s => 0 < z s), w s) * r^2 ≤
      ∑ s ∈ states, w s*(z s-mean)^2 := by
  classical
  rw [Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro s hs
  by_cases h : 0 < z s
  · rw [if_pos h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (by linarith) 2) (hw s hs)
  · rw [if_neg h]
    exact mul_nonneg (hw s hs) (sq_nonneg _)

omit [DecidableEq E] in
theorem allowance_bound (p a m : E → ℝ) (es : List E) (base Δ B : ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hbase : ∀ i, p i ≤ 2*base)
    (ha : ∀ i, 0 ≤ a i + m i) (hmax : ∀ i, a i + m i ≤ B+2) :
    allowance p (fun e => Δ*(a e+m e)) es ≤
      2*base*Δ^2*(B+2)*(es.map (fun i => a i + m i)).sum := by
  induction es with
  | nil => simp [allowance]
  | cons i es ih =>
    have hp' : p i*(1-p i) ≤ 2*base := by nlinarith only [hbase i, sq_nonneg (p i)]
    have hb : 0 ≤ 2*base := (hp i).1.trans (hbase i)
    have hsq := mul_le_mul_of_nonneg_right (hmax i) (ha i)
    have term : p i*(1-p i)*(Δ*(a i+m i))^2 ≤ 2*base*Δ^2*(B+2)*(a i+m i) := by
      calc
        _ ≤ 2*base*(Δ*(a i+m i))^2 := mul_le_mul_of_nonneg_right hp' (sq_nonneg _)
        _ = 2*base*Δ^2*((a i+m i)*(a i+m i)) := by ring
        _ ≤ 2*base*Δ^2*((B+2)*(a i+m i)) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hb (sq_nonneg _))
        _ = _ := by ring
    simp only [allowance, List.map_cons, List.sum_cons]
    linarith only [term,ih]

/-- Local Qwen3.5 9B submission for the cleared Chebyshev constant. -/
theorem cleared_tail (Δ A b : ℝ) (hlarge : 1 ≤ b*A) :
    16*Δ^4*(b*A+2) ≤ 48*Δ^4*b*A := by
  have h₁ : 0 ≤ Δ^4 := by positivity
  have h₂ : 2 ≤ 2 * (b * A) := by linarith [hlarge]
  have h₃ : 0 ≤ b * A - 1 := by linarith [hlarge]
  nlinarith [h₁, h₂, h₃]

/-- Actual overlap weights in (26), with each off-diagonal pair counted once. -/
noncomputable def overlap {X : Type*} [DecidableEq X] (g : ℝ) (out : E → Finset X)
    (e j : E) : ℝ := if e = j then 0 else g * (out e ∩ out j).card

/-- Equation (28) for a finite collection of Bernoulli-triggered erase sets. -/
theorem count_variance [Fintype E] {X : Type*} [DecidableEq X]
    (out : E → Finset X) (p a : E → ℝ) (es : List E) (Δ : ℕ) (g base B A : ℝ)
    (hg : 0 < g) (hd : 1 ≤ Δ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hbase : ∀ i, p i ≤ 2*base)
    (hb : 0 ≤ base) (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ a i)
    (hmax : ∀ i, a i + g*(out i).card ≤ B+2)
    (htotal : (es.map (fun i => a i + g*(out i).card)).sum ≤ 4*A/g)
    (degree : ∀ t, (Finset.univ.filter (fun j => t ∈ out j)).card ≤ Δ) :
    let Z := score a (fun e => g*(out e).card) (overlap g out)
    avg p (fun t => (Z t)^2) es ∅ - (avg p Z es ∅)^2 ≤ 8*base*(Δ:ℝ)^2*(B+2)*A/g := by
  classical
  let m := fun e => g*((out e).card:ℝ)
  have nonneg (e : E) : 0 ≤ m e := by dsimp [m]; positivity
  have hw (i j : E) : 0 ≤ overlap g out i j := by unfold overlap; split <;> positivity
  have sym (i j : E) : overlap g out i j = overlap g out j i := by
    by_cases h : i = j
    · rw [h]
    · simp [overlap,h,Ne.symm h,Finset.inter_comm]
  have deg (e : E) (t : Finset E) (h : e ∉ t) :
      (∑ j ∈ t, overlap g out e j) ≤ ((Δ:ℝ)-1)*m e := by
    calc
      _ = ∑ j ∈ t, g*((out e ∩ out j).card:ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne : e ≠ j := fun eq => h (eq.symm ▸ hj)
        simp [overlap,hne]
      _ ≤ _ := incident_sum out Δ g hg.le degree e t h
  have hs := score_variance p a m (overlap g out) Δ hp (by exact_mod_cast hd) ha nonneg hw sym
    (by intro i; simp [overlap]) deg es
  refine hs.trans ((allowance_bound p a m es base Δ B hp hbase
    (fun i => add_nonneg (ha i) (nonneg i)) hmax).trans ?_)
  calc
    _ ≤ 2*base*(Δ:ℝ)^2*(B+2)*(4*A/g) := by
      exact mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = _ := by ring

/-- Chebyshev's explicit constant in (27)–(28). -/
theorem count_tail_constant (Δ l φ A b : ℝ) (hd : 0 < Δ) (hl : 0 < l)
    (hf : 0 < φ) (ha : 0 < A) (hlarge : 1 ≤ b*A) :
    (8*(2*l/Δ)*Δ^2*(b*A+2)*A/(1/Δ)) / (((2*l/Δ)*φ*A/2)^2) ≤ 48*Δ^4*b/(l*φ^2) := by
  have eq : (8*(2*l/Δ)*Δ^2*(b*A+2)*A/(1/Δ)) / (((2*l/Δ)*φ*A/2)^2) =
      (16*Δ^4*(b*A+2))/(l*φ^2*A) := by
    field_simp
    ring
  rw [eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_right (cleared_tail Δ A b hlarge) (show 0 ≤ l*φ^2 by positivity)
  linarith only [h]

#print axioms rare_trigger_variance
#print axioms incident_sum
#print axioms positive_mass
#print axioms count_variance
#print axioms count_tail_constant
end KMeansOpeningCount
