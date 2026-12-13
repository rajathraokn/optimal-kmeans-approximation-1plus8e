import TaperRowComparison
import OAI.Combinatorics.KMedian.Rounding.RationalTaperData

namespace KMeansPivot
open Finset KMeansTargetLaw
namespace OpenAITaper
open OAI.MetricKMedian.Taper

private theorem marginal_eq_clip (P d v : ℚ) (hp : 0 ≤ P) :
    rationalMarginal P d v = clip P d v := by
  simp only [rationalMarginal, clip, mul_comm v d, ← max_div_div_right hp, zero_div, max_comm (0 : ℚ)]

/-- OpenAI chooses a possibly different inverse radius. Its computed probability
at every active provider is exactly the project's probability, including ties at
distance zero. The order isomorphism specifies the common zero-distance tie-break. -/
theorem sourceMarginals_eq_node {X J : Type*} [LinearOrder X] [LinearOrder J] [Fintype J]
    (A own : Finset X) (d : X → ℚ) (P g : ℚ) (k : ℕ) (e : J ≃o ↥A)
    (hp : 0 < P) (hP : P ≤ 1/2) (hg : 0 < g) (unit : g * (k : ℚ) = 1)
    (hk : k ≤ A.card) (hd : ∀ i ∈ A, 0 ≤ d i)
    (hs : own ⊆ A.filter (fun i => d i = 0)) (hc : own.card ≤ k) :
    ∀ j, sourceMarginals g P (fun z => d (e z).val)
      (univ.filter fun z => (e z).val ∈ own) k j = (node A own d P k).2 (e j).val := by
  classical
  let f : J ↪o X := e.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ A))
  let D := fun j : J => d (f j)
  let O := univ.filter (fun j : J => f j ∈ own)
  let Z := A.filter (fun i => d i = 0)
  have fval (j : J) : f j = (e j).val := rfl
  have onto {x : X} (hx : x ∈ A) : ∃ j, f j = x := by
    obtain ⟨j, hj⟩ := e.surjective (⟨x,hx⟩ : ↥A)
    exact ⟨j, congrArg Subtype.val hj⟩
  have zmap : (zeroSources D).map f.toEmbedding = Z := by
    ext x
    simp only [Z, zeroSources, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(e j).property, hj⟩
    · rintro ⟨hx,hz⟩
      obtain ⟨j,rfl⟩ := onto hx
      exact ⟨j,hz,rfl⟩
  have omap : O.map f.toEmbedding = own := by
    ext x
    simp only [O, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact hj
    · intro hx
      obtain ⟨j,rfl⟩ := onto (mem_filter.mp (hs hx)).1
      exact ⟨j,hx,rfl⟩
  have zcard : (zeroSources D).card = Z.card := by rw [← zmap, card_map]
  have coloc : rationalColocatedMass g D = (Z.card : ℚ) * g := by
    unfold rationalColocatedMass
    rw [← sum_filter]
    simpa only [sum_const, nsmul_eq_mul, zeroSources] using congrArg (fun n : ℕ => (n : ℚ)*g) zcard
  have big_iff : 1 ≤ rationalColocatedMass g D ↔ k ≤ Z.card := by
    rw [coloc, ← unit, mul_comm g, mul_le_mul_iff_left₀ hg]
    exact_mod_cast Iff.rfl
  have row := node_spec A own d P k hd hp hP hk hs hc
  change ∀ j, sourceMarginals g P D O k j = (node A own d P k).2 (f j)
  by_cases big : k ≤ Z.card
  · have eq : (zeroSelection D O k).map f.toEmbedding = KMeansHistory.orderedPad Z own k := by
      change (KMeansHistory.orderedPad (zeroSources D) O k).map f.toEmbedding = _
      rw [orderedPad_map, zmap, omap]
    intro j
    have mem : f j ∈ KMeansHistory.orderedPad Z own k ↔ j ∈ zeroSelection D O k := by
      rw [← eq]; exact mem_map' f.toEmbedding
    simp only [sourceMarginals, ite_eq_left (big_iff.mpr big), zeroMarginal, node,
      show k ≤ (A.filter fun i => d i = 0).card from big, ite_true]
    change (if j ∈ zeroSelection D O k then (1:ℚ) else 0) = (if f j ∈ KMeansHistory.orderedPad Z own k then 1 else 0)
    by_cases hj : j ∈ zeroSelection D O k
    · simp [hj, mem.mpr hj]
    · simp [hj, mem.not.mpr hj]
  · have pos : 0 < k := by by_contra! hz; simp [show k = 0 by omega] at unit
    obtain ⟨v,hv⟩ := node_has_clip_row A own d P k big pos row.2.1
    have cardJ : Fintype.card J = A.card := by simpa using Fintype.card_congr e.toEquiv
    have total : (1:ℝ) ≤ ∑ _ : J, (g:ℝ) := by
      rw [sum_const, card_univ, nsmul_eq_mul, cardJ]
      exact_mod_cast (show (1:ℚ) ≤ A.card * g by
        rw [← unit, mul_comm g]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hg.le)
    have hO : ∀ j ∈ O, D j = 0 := fun j hj => (mem_filter.mp (hs (mem_filter.mp hj).2)).2
    have hOc : O.card ≤ k := by rwa [← omap, card_map] at hc
    have spec := rational_data g P D O k (by exact_mod_cast hg) (by exact_mod_cast unit)
      (by exact_mod_cast hp) (by
        have h : (2:ℝ)*(P:ℝ) ≤ 1 := by exact_mod_cast (show 2*P ≤ 1 by linarith)
        linarith) (fun j => hd _ (e j).property) total hO hOc
    have rule (j : J) : sourceMarginals g P D O k j = clip P (D j) (inverseRadius g P D) := by
      rw [sourceMarginals, ite_eq_right (big_iff.not.mpr big), marginal_eq_clip _ _ _ hp.le]
    have s1 : (∑ j, clip P (D j) (inverseRadius g P D)) = (k:ℚ) := by
      simpa only [← rule] using spec.2.2.2.2.1
    have s2 : (∑ j, clip P (D j) v) = (k:ℚ) := by
      calc
        _ = ∑ j : J, (node A own d P k).2 (e j).val := Finset.sum_congr rfl fun j _ => (hv _).symm
        _ = ∑ i : ↥A, (node A own d P k).2 i.val := e.toEquiv.sum_comp (fun i : ↥A => (node A own d P k).2 i.val)
        _ = _ := (sum_coe_sort _ _).trans row.2.1
    intro j
    rw [rule, hv]
    exact clipped_rows_unique univ D P _ _ hp.le (fun k _ => hd _ (e k).property)
      (s1.trans s2.symm) j (mem_univ _)

#print axioms sourceMarginals_eq_node
end OpenAITaper
end KMeansPivot
