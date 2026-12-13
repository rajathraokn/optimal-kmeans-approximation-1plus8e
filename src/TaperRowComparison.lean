import PivotRadius

/-! Row-level facts for connecting the k-means pivot to OpenAI's taper program. -/
namespace KMeansPivot
open KMeansTargetLaw Finset
variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

omit [LinearOrder X] in
/-- At fixed total mass, the clipped probabilities are unique even when
the inverse radius belongs to a whole interval of solutions. -/
theorem clipped_rows_unique (S : Finset X) (d : X → ℚ) (P v w : ℚ)
    (hP : 0 ≤ P) (hd : ∀ i ∈ S, 0 ≤ d i)
    (mass : (∑ i ∈ S, clip P (d i) v) = ∑ i ∈ S, clip P (d i) w) :
    ∀ i ∈ S, clip P (d i) v = clip P (d i) w := by
  have mono {a b : ℚ} (h : a ≤ b) (i : X) (hi : i ∈ S) :
      clip P (d i) b ≤ clip P (d i) a := by
    unfold clip
    exact min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left h (hd i hi)) _) hP))
  rcases le_total w v with h | h
  · exact (sum_eq_sum_iff_of_le (mono h)).mp mass
  · intro i hi
    exact ((sum_eq_sum_iff_of_le (mono h)).mp mass.symm i hi).symm

/-- Order-preserving relabelling keeps the tie-break used by both zero-radius branches. -/
theorem orderedPad_map (f : X ↪o Y) (F S : Finset X) (k : ℕ) :
    (KMeansHistory.orderedPad F S k).map f.toEmbedding =
      KMeansHistory.orderedPad (F.map f.toEmbedding) (S.map f.toEmbedding) k := by
  unfold KMeansHistory.orderedPad
  rw [map_union, card_map, ← Finset.map_sdiff, ← StrictMonoOn.map_finsetSort f.toEmbedding (F \ S) (f.strictMono.strictMonoOn _)]
  congr 1
  rw [← List.map_take]
  ext y
  simp only [Finset.mem_map, List.mem_toFinset, List.mem_map]

/-- In the nonzero-radius branch the project row has some common inverse radius.
The actual value of that witness will not matter. -/
theorem node_has_clip_row (F own : Finset X) (d : X → ℚ) (P : ℚ) (k : ℕ)
    (small : ¬ k ≤ (F.filter fun i => d i = 0).card)
    (positive : 0 < k)
    (sum : (∑ i ∈ F, (node F own d P k).2 i) = (k : ℚ)) :
    ∃ v, ∀ i, (node F own d P k).2 i = clip P (d i) v := by
  unfold node at sum ⊢
  simp only [ite_eq_right small] at sum ⊢
  split
  · exact ⟨_, fun _ => rfl⟩
  · rename_i h
    simp [h] at sum
    exact False.elim ((Nat.cast_pos.mpr positive : (0:ℚ) < k).ne sum)

#print axioms clipped_rows_unique
end KMeansPivot
