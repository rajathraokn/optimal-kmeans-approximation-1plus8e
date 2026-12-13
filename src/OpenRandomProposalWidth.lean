import PivotProposals
import OpenRandomBlockChain
namespace KMeansPivot
open KMeansSupport
open private KMeansPivot.bernoulli_domain from PivotProposals
noncomputable section

/-- Binary width of the compressed proposal weights on a sampled trigger branch. -/
theorem random_proposal_width [LinearOrder X] (F : Finset X) (p : X → ℚ) (d b : ℕ)
    (range : ∀ i ∈ F, 0 ≤ p i ∧ p i ≤ 1)
    (inputs : ∀ i ∈ F, ∃ D : ℕ, 0 < D ∧ D ≤ 2^b ∧ ∃ v : ℤ, (v:ℚ) = (D:ℚ)*p i) :
    let out := (proposals F p d range).val
    ∃ B : ℕ, 0 < B ∧ B ≤ 2^(F.card*(b+2*((1+F.card)^d+1)^2)) ∧
      ∀ a ∈ out, ∃ z : ℤ, (z:ℚ) = (B:ℚ)*a.1 := by
  let xs := F.sort (· ≤ ·)
  let bs := xs.map (bernoulliBlock p)
  have dom : domain bs = F := (KMeansPivot.bernoulli_domain xs p).trans (Finset.sort_toFinset _ _)
  have dis : bs.Pairwise (fun a c => Disjoint a.1 c.1) :=
    List.pairwise_map.mpr ((Finset.sort_nodup _ _).imp (fun h => by simpa [bernoulliBlock] using h))
  have ok a (ha : a ∈ bs) : IsLaw a.2 ∧ ∀ z ∈ a.2, z.2 ⊆ a.1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p0,p1⟩ := range i ((Finset.mem_sort _).mp hi)
    simp [bernoulliBlock,IsLaw,p0,sub_nonneg.mpr p1]
  have leaf a (ha : a ∈ bs) : ∃ D : ℕ, 0 < D ∧ D ≤ 2^b ∧
      ∀ z ∈ a.2, ∃ v : ℤ, (v:ℚ) = (D:ℚ)*z.1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨D,dp,bd,v,hv⟩ := inputs i ((Finset.mem_sort _).mp hi)
    refine ⟨D,dp,bd,?_⟩
    intro z hz
    simp only [bernoulliBlock,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨v,hv⟩
    · refine ⟨(D:ℤ)-v, ?_⟩
      push_cast
      rw [hv]
      ring
  obtain ⟨B,hB,cap,integers⟩ := random_block_chain bs d b dis ok leaf
  have count : bs.length = F.card := by simp [bs,xs]
  exact ⟨B,hB,by simpa only [dom,count] using cap,integers⟩

#print axioms random_proposal_width
end
end KMeansPivot
