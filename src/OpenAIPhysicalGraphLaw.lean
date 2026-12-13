import OpenAIIntegerAtoms
import OAI.Combinatorics.KMedian.Sparse.SparseGraphLaw

/-! Interpretation of the actual OpenAI integer graph law, with its own
support order, as a law satisfying the physical k-means graph contract. -/
namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding Finset OAI.MetricKMedian

variable {F : Type*} {Δ n : ℕ} [DecidableEq F] [LinearOrder (Copy F Δ)]

noncomputable def openAIGraphLaw (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ)
    (e : Fin n ≃ ↥A) : Law (Graph F Δ) :=
  physicalEdgeLaw e (integerLawAtoms (SparseGraph.law (sparseGraphInput A geom clock e)))

/-- The project graph specification for OpenAI's own algorithm. This transfers
support and moments without equating its atom order with the old pivot code. -/
theorem openAIGraphLaw_spec (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ)
    (mass : Δ ≤ A.card) (e : Fin n ≃ ↥A) :
    let M := openAIGraphLaw A geom clock e
    let q := fun i => (pivotNode A geom clock i).2
    IsLaw M ∧ M.length ≤ (1+A.card*A.card)^2+1 ∧
      (∀ a ∈ M, a.2 ⊆ A ×ˢ A ∧ admissible A a.2 ∧ ∀ i ∈ A, ∀ h ∈ inbound A a.2 i, 0 < q i h) ∧
      (∀ i ∈ A, ∀ h ∈ A, mean M (hit {(i,h)}) = q i h) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ h ∈ A, ∀ k ∈ A,
        mean M (hit {(i,h),(j,k)}) = q i h*q j k := by
  dsimp only
  let Q := sparseGraphInput A geom clock e
  let μ := SparseGraph.law Q
  obtain ⟨bounds, totals, _⟩ := sparseGraphInput_spec A geom clock mass e
  obtain ⟨len, degree, single, pair⟩ := SparseGraph.law_spec Q Δ bounds totals
  have fixed := SparseGraph.law_fixed Q Δ bounds totals
  have size : n = A.card := by simpa using Fintype.card_congr e
  have pre {x : Copy F Δ} (hx : x ∈ A) : ∃ t, (e t).val = x := by
    obtain ⟨t, h⟩ := e.surjective (⟨x,hx⟩ : ↥A)
    exact ⟨t,congrArg Subtype.val h⟩
  refine ⟨physicalEdgeLaw_isLaw e _ (integerLawAtoms_valid μ), ?_, ?_, ?_, ?_⟩
  · simp only [openAIGraphLaw,physicalEdgeLaw,List.length_map,integerLawAtoms,List.length_ofFn]
    exact len.trans (by simpa only [size] using sparseGraph_size_fits (n*n))
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hb
    let G := μ.states[t.val]
    refine ⟨physicalEdges_subset e G, physicalEdges_admissible A geom clock mass e G (degree t)
      (fun h i => (fixed t h i).1), ?_⟩
    intro i hi h hh
    obtain ⟨j,rfl⟩ := pre hi
    simp only [inbound, Finset.mem_filter] at hh
    obtain ⟨v,rfl⟩ := pre hh.1
    exact physicalEdges_positive A geom clock mass e G (fun h i => (fixed t h i).2) j v hh.2
  · intro i hi h hh
    obtain ⟨j,rfl⟩ := pre hi
    obtain ⟨v,rfl⟩ := pre hh
    rw [openAIGraphLaw, physicalEdgeLaw_single, integerLawAtoms_mean]
    exact single v j
  · intro i hi j hj hij h hh k hk
    obtain ⟨a,rfl⟩ := pre hi
    obtain ⟨b,rfl⟩ := pre hj
    obtain ⟨c,rfl⟩ := pre hh
    obtain ⟨v,rfl⟩ := pre hk
    rw [openAIGraphLaw, physicalEdgeLaw_pair, integerLawAtoms_mean]
    exact pair c v a b (fun eq => hij (congrArg (fun t => (e t).val) eq))

#print axioms openAIGraphLaw_spec
end KMeansPhysicalCopies
