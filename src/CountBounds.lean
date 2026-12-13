import IssuedPlan

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansStageA KMeansBundleClosing
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

def Counts.valid (n : Counts ι κ) (E : Finset ι) (D : ι → Finset κ) (q : Point ι) :=
  ∀ i ∈ E,n.opening i≤⌈q i⌉₊ ∧ n.nominal i≤n.opening i ∧
    ∀ s,n.activation i s≤n.opening i ∧ (s ∉ D i → n.activation i s=0)

omit [LinearOrder ι] [LinearOrder κ] in
theorem upper_endpoint (q : ℚ) (nn : 0≤q) (nonint : q≠(⌊q⌋₊:ℚ)) : ⌊q⌋₊+1≤⌈q⌉₊ := by
  have cmp := (lt_of_le_of_ne (Nat.floor_le nn) nonint.symm).trans_le (Nat.le_ceil q)
  exact_mod_cast (show ⌊q⌋₊<⌈q⌉₊ by exact_mod_cast cmp)

omit [LinearOrder ι] in
theorem integral_cap (β q y : Point ι) (i : ι) (nn : 0≤q i) (endpt : y i=0 ∨ y i=width β q i) :
    integralCount q y i≤⌈q i⌉₊ := by
  by_cases z : y i=0
  · simpa [integralCount,z] using (show ⌊q i⌋₊≤⌈q i⌉₊ by
      exact_mod_cast (Nat.floor_le nn).trans (Nat.le_ceil _))
  · have eq := endpt.resolve_left z
    have nonint (h : q i=(⌊q i⌋₊:ℚ)) := z (eq.trans
      (show width β q i=0 by change β i*(if q i=(⌊q i⌋₊:ℚ) then 0 else 1)=0; rw [if_pos h,mul_zero]))
    simpa [integralCount,z] using upper_endpoint (q i) nn nonint

omit [LinearOrder ι] in
theorem integral_valid (E : Finset ι) (D : ι → Finset κ) (a : ι → ℕ) (q : Point ι)
    (cap : ∀ i ∈ E,a i≤⌈q i⌉₊) : (integralTable D a).valid E D q := by
  intro i hi
  refine ⟨cap i hi,le_rfl,?_⟩
  intro s
  by_cases h : s ∈ D i <;> simp [integralTable,issued,h]

theorem special_valid (E : Finset ι) (D : ι → Finset κ) (a : ι → ℕ) (q : Point ι) (e : ι)
    (m : ℕ) (W : Finset κ) (bit : Bool) (sub : W ⊆ D e) (sp : m+1≤⌈q e⌉₊)
    (cap : ∀ i ∈ E,i≠e → a i≤⌈q i⌉₊) : (specialTable D a e m W bit).valid E D q := by
  intro i hi
  by_cases eq : i=e
  · subst i
    refine ⟨by simpa [specialTable] using sp,?_,?_⟩
    · cases bit <;> simp [specialTable]
    · intro s
      by_cases ds : s ∈ D e
      · by_cases ws : s ∈ W <;> simp [specialTable,issued,ds,ws]
      · have ws : s ∉ W := fun h => ds (sub h)
        simp [specialTable,issued,ds,ws]
  · refine ⟨by simpa [specialTable,eq] using cap i hi eq,by simp [specialTable,eq],?_⟩
    intro s
    by_cases ds : s ∈ D i <;> simp [specialTable,issued,eq,ds]

#print axioms special_valid
end KMeansStarPlan
