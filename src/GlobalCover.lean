import TreeData

namespace KMeansCentered
open KMeansBox KMeansKernel

def slab (i : Fin 32) : Region :=
  ![⟨(i.val:ℚ)/32,(i.val+1:ℚ)/32⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩]

private theorem slab_exists (x : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1) :
    ∃ i : Fin 32, (slab i 0).holds x := by
  by_cases endpt : x=1
  · subst x
    refine ⟨31,?_⟩
    norm_num [slab,Box.holds,show (31:Fin 32).val=31 by decide]
  let n := ⌊32*x⌋₊
  have pos : 0 ≤ 32*x := by positivity
  have low : (n:ℝ) ≤ 32*x := Nat.floor_le pos
  have hi : 32*x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have small : (n:ℝ) < 32 := by linarith [lt_of_le_of_ne hX endpt]
  have range : n < 32 := by exact_mod_cast small
  refine ⟨⟨n,range⟩,?_⟩
  change (((n:ℚ)/32:ℚ):ℝ) ≤ x ∧ x ≤ ((((n:ℚ)+1)/32:ℚ):ℝ)
  push_cast
  constructor <;> linarith

/-- Acceptance of every one of the 96 original clock slabs discharges the
exact global proposition consumed by the approximation theorem. -/
theorem remaining_of_certified
    (block00 : ∀ i, Certified (slab i) false false)
    (block01 : ∀ i, Certified (slab i) false true)
    (block11 : ∀ i, Certified (slab i) true true) : remaining := by
  intro e e' x v U Z hx hX hv hV hu hz hw ho W w y τ P a ht _ _
  obtain ⟨i,hi⟩ := slab_exists x hx hX
  have certified : Certified (slab i) e e' := by
    cases e <;> cases e'
    · exact block00 _
    · exact block01 _
    · rcases ho with ⟨h,_⟩ | ⟨h,_⟩ <;> cases h
    · exact block11 _
  let p : Fin 4 → ℝ := ![x,v,U,Z]
  have bp : ∀ j, (slab i j).holds (p j) := by
    intro j
    fin_cases j
    · exact hi
    · change ((0:ℚ):ℝ) ≤ v ∧ v ≤ ((1:ℚ):ℝ)
      simpa only [Rat.cast_zero,Rat.cast_one] using! And.intro hv hV
    · change ((0:ℚ):ℝ) ≤ U ∧ U ≤ ((1:ℚ):ℝ)
      push_cast
      exact ⟨hu,by linarith⟩
    · change ((0:ℚ):ℝ) ≤ Z ∧ Z ≤ ((1:ℚ):ℝ)
      push_cast
      exact ⟨hz,by linarith⟩
  obtain ⟨t,t',lo,high,lo',high',bounds⟩ := certified p bp hu hz hw ho ht
  exact ⟨t,t',lo,high,lo',high',fun b b' => sub_nonpos.mp (bounds b b')⟩

#print axioms remaining_of_certified
end KMeansCentered
