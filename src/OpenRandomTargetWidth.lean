import PivotTarget
namespace KMeansPivot
noncomputable section

/-- All edge choices for a target use integer multiples of one common unit. -/
theorem random_target_width [LinearOrder X] (F : Finset X) (k b : ℕ) (q : X → ℚ)
    (bits : ∀ i ∈ F, (q i).den ≤ 2^b) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(F.card*b) ∧
      ∀ a ∈ target F k q, ∃ z : ℤ, (z:ℚ) = (D:ℚ)*a.1 :=
  by
    let D := ∏ i ∈ F, (q i).den
    have pos : 0 < D := Finset.prod_pos (fun i _ => (q i).pos)
    refine ⟨D,pos,?_,?_⟩
    · have h := Finset.prod_le_prod bits
      simpa [D, ← pow_mul, Nat.mul_comm] using h
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    refine ⟨(v.1:ℤ),?_⟩
    change ((v.1:ℤ):ℚ) = (D:ℚ)*((v.1:ℚ)/D)
    have nonzero : (D:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    field_simp [nonzero]
    norm_cast
#print axioms random_target_width
end
end KMeansPivot
