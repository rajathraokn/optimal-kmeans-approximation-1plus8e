import ClippedRadius
import RationalBudget

namespace KMeansPivot
open KMeansTargetLaw
open private KMeansTargetLaw.verifiedRoots from ClippedRadius
variable {X : Type*} [LinearOrder X]

/-- The clipped radius and row probabilities, with ordered ties at distance zero. -/
def node (F own : Finset X) (d : X → ℚ) (τ : ℚ) (k : ℕ) : ℚ × (X → ℚ) :=
  let Z := F.filter (fun i => d i=0)
  if k ≤ Z.card then (0,fun i => if i ∈ KMeansHistory.orderedPad Z own k then 1 else 0)
  else
    let V := KMeansTargetLaw.verifiedRoots F d τ k
    if hv : V.Nonempty then
      let v := V.max' hv
      (1/v,fun i => clip τ (d i) v)
    else (0,fun _ => 0)

theorem node_spec (F own : Finset X) (d : X → ℚ) (τ : ℚ) (k : ℕ)
    (hd : ∀ i ∈ F, 0 ≤ d i) (ht : 0 < τ) (hT : τ ≤ 1/2) (hk : k ≤ F.card)
    (hown : own ⊆ F.filter (fun i => d i=0)) (hc : own.card ≤ k) :
    let N := (node F own d τ k).1
    let q := (node F own d τ k).2
    0 ≤ N ∧ (∑ i ∈ F, q i)=k ∧ (∀ i ∈ own, q i=1) ∧
    ∀ i ∈ F, (0 ≤ q i ∧ q i ≤ 1) ∧ (q i<1 → N*(1-τ*q i) ≤ d i) ∧
      (0<q i → d i ≤ N*(1-τ*q i)) := by
  let Z := F.filter (fun i => d i=0)
  by_cases big : k ≤ Z.card
  · let H := KMeansHistory.orderedPad Z own k
    obtain ⟨inc,located,card⟩ := KMeansHistory.orderedPad_spec Z own k hown hc big
    have sub : H ⊆ F := Finset.Subset.trans located (Finset.filter_subset _ _)
    have fil : F.filter (fun i => i ∈ H)=H := by ext i; simp; exact fun h => sub h
    have value : node F own d τ k=(0,fun i => if i ∈ H then 1 else 0) := by
      change (if k ≤ Z.card then _ else _) = _
      rw [if_pos big]
    rw [value]
    refine ⟨le_rfl,?_,?_,?_⟩
    · change (∑ i ∈ F, if i ∈ H then (1:ℚ) else 0)=k
      rw [← Finset.sum_filter,fil]; simp [H,card]
    · intro i hi; exact if_pos (inc hi)
    · intro i hi
      by_cases h : i ∈ H
      · have dz := (Finset.mem_filter.mp (located h)).2
        simp [h,dz]
      · simp [h,hd i hi]
  · have eq : node F own d τ k = targetNode F own d τ k := by
      simp only [node,targetNode,show ¬ k ≤ (F.filter (fun i => d i=0)).card from big,if_false]
    rw [eq]
    exact node_marginals F own d τ k hd ht hT hk hown hc

#print axioms node_spec
end KMeansPivot
