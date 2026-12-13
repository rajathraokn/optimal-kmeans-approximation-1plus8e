import PhysicalPotential

namespace KMeansPhysicalCopies
open scoped Classical
noncomputable section

theorem reset_makes_full (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ)
    (w : Sample F Δ) (f : F) (reset : f ∈ resetAt A G B w) :
    slots Δ f ⊆ update A G B w := by
  intro i hi
  have e := (mem_slots i f).mp hi
  apply (mem_next A (erasedAt A G B w) (resetAt A G B w) i).mpr
  exact Or.inr (e ▸ reset)

theorem erasure_opens_source (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ)
    (w : Sample F Δ) (i : Copy F Δ) (lost : i ∈ erasedAt A G B w) :
    ∃ h ∈ inbound A G i, h.1 ∈ resetAt A G B w := by
  cases w with
  | inl raw =>
      exact balanced_cause A G B raw i lost
  | inr raw =>
      exact unbalanced_cause A G B raw i lost

theorem removed_cause (A I : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ)
    (w : Sample F Δ) (i : Copy F Δ) (prior : i ∈ I) (lost : i ∉ remain A I G B w) :
    i ∈ erasedAt A G B w ∨ i.1 ∈ resetAt A G B w := by
  by_cases h : i ∈ erasedAt A G B w
  · exact Or.inl h
  · right
    by_contra absent
    apply lost
    exact (mem_old I (erasedAt A G B w) (resetAt A G B w) i).mpr ⟨⟨prior, h⟩, absent⟩

theorem intact_radius (j i : X) [PseudoMetricSpace X] (R : ℝ) (close : dist j i ≤ R) :
    dist j i ≤ 5*R := by
  have hnonneg : 0 ≤ dist j i := dist_nonneg (x:=j) (y:=i)
  linarith [close, hnonneg]

end
end KMeansPhysicalCopies
