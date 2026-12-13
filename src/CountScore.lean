import CountMoments

namespace KMeansCountLaw
open KMeansHistory KMeansOpeningCount
open scoped BigOperators
variable {E : Type*} [DecidableEq E]

theorem inter_sum (U S : Finset E) (f : E → ℝ) :
    (∑ i ∈ U ∩ S, f i) = ∑ i ∈ U, if i ∈ S then f i else 0 := by
  rw [← Finset.sum_filter]
  congr 1

theorem score_expansion (U S : Finset E) (a m : E → ℝ) (w : E → E → ℝ) :
    score a m w (U ∩ S) = (∑ i ∈ U, (a i-m i)*chi {i} S)+
      (1/2:ℝ)*(∑ i ∈ U, ∑ j ∈ U, w i j*chi {i,j} S) := by
  unfold score
  rw [inter_sum,inter_sum]
  have first : (∑ i ∈ U, if i ∈ S then a i-m i else 0) = ∑ i ∈ U, (a i-m i)*chi {i} S := by
    apply Finset.sum_congr rfl
    intro i _; by_cases h : i ∈ S <;> simp [chi,h]
  rw [first]
  congr 1
  rw [div_eq_inv_mul,one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ S
  · rw [if_pos h,inter_sum]
    apply Finset.sum_congr rfl
    intro j _; by_cases hj : j ∈ S <;> simp [chi,Finset.insert_subset_iff,h,hj]
  · simp [chi,Finset.insert_subset_iff,h]

theorem score_span (U : Finset E) (a m : E → ℝ) (w : E → E → ℝ) :
    Span U 2 (fun s => score a m w (U ∩ s)) := by
  simp_rw [score_expansion]
  apply Span.plus
  · apply Span.finSum
    intro i hi
    exact (Span.atom {i} (Finset.singleton_subset_iff.mpr hi) (by simp)).scale _
  · apply Span.scale
    apply Span.finSum
    intro i hi
    apply Span.finSum
    intro j hj
    have card : ({i,j} : Finset E).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact (Span.atom {i,j} (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)) card).scale _

theorem avg_congr_on (p : E → ℝ) (U : Finset E) (f g : Finset E → ℝ)
    (same : ∀ s ⊆ U, f s = g s) (xs : List E) (xsU : ∀ e ∈ xs, e ∈ U)
    (s : Finset E) (sU : s ⊆ U) : avg p f xs s = avg p g xs s := by
  induction xs generalizing s with
  | nil => exact same s sU
  | cons i xs ih =>
    have ti e (he : e ∈ xs) := xsU e (List.mem_cons_of_mem _ he)
    simp only [avg,ih ti s sU,ih ti _ (Finset.insert_subset (xsU i (by simp)) sU)]

theorem compressed_score (U : Finset E) (l : KMeansHistory.Law (Finset E))
    (p a m : E → ℝ) (w : E → E → ℝ)
    (mom : ∀ H ⊆ U, H.card≤4 → expect l (chi H)=∏ j ∈ H, p j) :
    let Z := score a m w
    expect l (fun s => Z (U ∩ s)) = avg p Z U.toList ∅ ∧
    expect l (fun s => (Z (U ∩ s))^2) = avg p (fun s => (Z s)^2) U.toList ∅ := by
  let Z := score a m w
  let f := fun s => Z (U ∩ s)
  have f2 : Span U 2 f := score_span U a m w
  have f4 : Span U 4 (fun s => (f s)^2) := by simpa only [pow_two] using f2.prod f2
  have equal s (sub : s ⊆ U) : f s = Z s := by simp [f,Finset.inter_eq_right.mpr sub]
  constructor
  · exact (transfer p l (fun H us deg => mom H us (by omega)) f2).trans
      (avg_congr_on p U f Z equal _ (fun _ => Finset.mem_toList.mp) _ (Finset.empty_subset _))
  · exact (transfer p l mom f4).trans (avg_congr_on p U _ _ (fun s h => congrArg (·^2) (equal s h))
      _ (fun _ => Finset.mem_toList.mp) _ (Finset.empty_subset _))

/-- The moment premises are the actual rational interface supplied by the
compressed trigger law. We intersect proposals with the eligible event
domain before evaluating the count statistic. -/
theorem compressed_score_rational (U : Finset E) (lst : KMeansSupport.Law (Finset E))
    (law : KMeansSupport.IsLaw lst) (p : E → ℚ) (a m : E → ℝ) (w : E → E → ℝ)
    (mom : ∀ H ⊆ U, H.card≤4 → KMeansSupport.mean lst (KMeansSupport.hit H)=∏ j ∈ H, p j) :
    let l : KMeansHistory.Law (Finset E) := ⟨lst,law.1,law.2⟩
    let Z := score a m w
    expect l (fun s => Z (U ∩ s)) = avg (fun e => (p e:ℝ)) Z U.toList ∅ ∧
    expect l (fun s => (Z (U ∩ s))^2) = avg (fun e => (p e:ℝ)) (fun s => (Z s)^2) U.toList ∅ := by
  apply compressed_score
  intro H sub d
  have eq := congrArg (fun q : ℚ => (q:ℝ)) (mom H sub d)
  simp only [KMeansSupport.mean,Rat.cast_list_sum,Rat.cast_prod] at eq
  dsimp only [expect,expList]
  convert eq using 1
  simp only [List.map_map,Function.comp_def,Rat.cast_mul]
  congr 1
  apply List.map_congr_left
  intro e _
  rw [show (KMeansSupport.hit H e.2:ℝ) = chi H e.2 by
    by_cases h : H ⊆ e.2 <;> simp [KMeansSupport.hit,chi,h]]

#print axioms compressed_score_rational
end KMeansCountLaw
