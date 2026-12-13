import PivotBlocks
import OpenRandomCompressedTable
namespace KMeansPivot
open KMeansSupport
noncomputable section

/-- Propagate input bit widths through the actual graph-block merge. Its
denominator expenditure is additive across a merge tree at fixed feature order. -/
theorem random_merge_width [LinearOrder X] (A B : Finset X) (dis : Disjoint A B) (d : ℕ)
    (L R : Law (Finset X)) (l : IsLaw L) (r : IsLaw R)
    (sA : ∀ a ∈ L, a.2 ⊆ A) (sB : ∀ a ∈ R, a.2 ⊆ B)
    (DL DR x y : ℕ) (lp : 0 < DL) (rp : 0 < DR) (lx : DL ≤ 2^x) (ry : DR ≤ 2^y)
    (left : ∀ a ∈ L, ∃ z : ℤ, (z:ℚ) = (DL:ℚ)*a.1)
    (right : ∀ a ∈ R, ∃ z : ℤ, (z:ℚ) = (DR:ℚ)*a.1) :
    let out := (extendBlock A B dis d L R l r sA sB).val
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(x+y+2*((1+(A ∪ B).card)^d+1)^2) ∧
      ∀ a ∈ out, ∃ z : ℤ, (z:ℚ) = (D:ℚ)*a.1 := by
  let raw := L.flatMap fun a => R.map (fun b => (a.1*b.1,a.2 ∪ b.2))
  have ok : IsLaw raw := product_valid L R (fun s t => s ∪ t) l r
  have prod : ∀ a ∈ raw, ∃ z : ℤ, (z:ℚ) = ((DL*DR:ℕ):ℚ)*a.1 := by
    intro z hz
    obtain ⟨a,ha,child⟩ := List.mem_flatMap.mp hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp child
    obtain ⟨u,hu⟩ := left a ha
    obtain ⟨w,hw⟩ := right v hv
    refine ⟨u*w,?_⟩
    simp only [Int.cast_mul,hu,hw,Nat.cast_mul]
    ring
  have dp := Nat.mul_pos lp rp
  have cap : DL*DR ≤ 2^(x+y) := by simpa only [pow_add] using Nat.mul_le_mul lx ry
  let domain := A ∪ B
  let fsets := featureSets domain d
  let ints : List (Finset X → ℤ) := fsets.map (fun H S => if H ⊆ S then 1 else 0)
  have bin : ∀ f ∈ ints, ∀ a ∈ raw, |f a.2| ≤ 1 := by
    intro f hf a _
    obtain ⟨H,_,rfl⟩ := List.mem_map.mp hf
    by_cases h : H ⊆ a.2 <;> simp [h]
  have fs : ints.map (fun f S => (f S:ℚ)) = fsets.map indicator := by
    simp only [ints,List.map_map]
    apply List.map_congr_left
    intro H _
    funext S
    by_cases h : H ⊆ S <;> simp [indicator,Function.comp_def,h]
  have budget : ints.length ≤ (1+domain.card)^d := by
    simpa [ints,fsets] using feature_count domain d
  unfold extendBlock
  dsimp only
  split
  · exact ⟨DL*DR,dp,cap.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),prod⟩
  · obtain ⟨Q,hq,qb,atoms⟩ := random_compressed_table raw ints ok bin (DL*DR) (x+y) dp cap prod
    rw [fs] at atoms
    exact ⟨Q,hq,qb.trans (by gcongr),atoms⟩

#print axioms random_merge_width
end
end KMeansPivot
