import PivotBlocks
import RoundingLaws

namespace KMeansPivot
open KMeansSupport
open private KMeansSupport.possible_subset from FiniteSupport
variable {X : Type*} [LinearOrder X]

def bernoulliBlock (p : X → ℚ) (i : X) : Block X := ({i}, [(p i,{i}),(1-p i,∅)])

private theorem bernoulli_domain (xs : List X) (p : X → ℚ) :
    domain (xs.map (bernoulliBlock p)) = xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons i xs ih => ext x; simp [domain,bernoulliBlock,ih]

/-- A deterministic implementation for the actual per-branch Bernoulli
parameters. All joint inclusion probabilities up to degree d are exact. -/
def proposals (F : Finset X) (p : X → ℚ) (d : ℕ) (range : ∀ i ∈ F, 0 ≤ p i ∧ p i ≤ 1) :
    {M : Law (Finset X) // M.length ≤ (1+F.card)^d+1 ∧ IsLaw M ∧
      (∀ a ∈ M, a.2 ⊆ F) ∧ ∀ H ⊆ F, H.card ≤ d → mean M (hit H) = ∏ i ∈ H, p i} := by
  let xs := F.sort (· ≤ ·)
  let bs := xs.map (bernoulliBlock p)
  have dom : domain bs = F := (bernoulli_domain xs p).trans (Finset.sort_toFinset _ _)
  have dis : bs.Pairwise (fun a b => Disjoint a.1 b.1) :=
    List.pairwise_map.mpr ((Finset.sort_nodup _ _).imp (fun h => by simpa [bernoulliBlock] using h))
  have ok b (hb : b ∈ bs) : IsLaw b.2 ∧ ∀ a ∈ b.2, a.2 ⊆ b.1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    obtain ⟨p0,p1⟩ := range i ((Finset.mem_sort _).mp hi)
    simp [bernoulliBlock,IsLaw,p0,sub_nonneg.mpr p1]
  let out := compressBlocks bs d dis ok
  refine ⟨out.val, out.property.1.trans_eq (by rw [dom]),out.property.2.1,?_,?_⟩
  · intro a ha
    exact dom ▸ KMeansSupport.possible_subset bs (fun b hb => (ok b hb).2) _ (out.property.2.2.1 a ha)
  · intro H hf hc
    rw [out.property.2.2.2 H (dom ▸ hf) hc]
    let term (i : X) := mean (bernoulliBlock p i).2 (hit (H ∩ (bernoulliBlock p i).1))
    have eval (i : X) : term i = if i ∈ H then p i else 1 := by
      by_cases h : i ∈ H
      · simp [term,bernoulliBlock,mean,hit,h,Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr h)]
      · have eq : H ∩ {i}=∅ := by ext x; simp; rintro _ rfl; contradiction
        simp [term,bernoulliBlock,mean,hit,eq,h]
    have prodEq : (xs.map term).prod = ∏ i ∈ F, term i := by
      rw [((Finset.sort_perm_toList F (· ≤ ·)).map term).prod_eq, Finset.prod_map_toList]
    have source : ideal bs H = (xs.map term).prod := by
      unfold ideal
      rw [List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro i _
      apply congrArg (mean (bernoulliBlock p i).2)
      apply congrArg hit
      ext t
      simp
    rw [source,prodEq]
    simp_rw [eval]
    rw [← Finset.prod_filter,show F.filter (· ∈ H) = H by ext i; simp; exact fun h => hf h]

#print axioms proposals
end KMeansPivot
