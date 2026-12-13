import OpenRandomMergeWidth
namespace KMeansPivot
open KMeansSupport
open private KMeansSupport.possible_subset KMeansSupport.domain_disjoint from FiniteSupport
noncomputable section

/-- A common denominator of polynomial bit width for the actual recursive
compression on all graph or trigger blocks, given bit bounds for its leaves. -/
theorem random_block_chain [LinearOrder X] (bs : List (Block X)) (d b : ℕ)
    (disjoint : bs.Pairwise (fun a c => Disjoint a.1 c.1))
    (valid : ∀ a ∈ bs, IsLaw a.2 ∧ ∀ z ∈ a.2, z.2 ⊆ a.1)
    (leaf : ∀ a ∈ bs, ∃ D : ℕ, 0 < D ∧ D ≤ 2^b ∧
      ∀ z ∈ a.2, ∃ v : ℤ, (v:ℚ) = (D:ℚ)*z.1) :
    let out := (compressBlocks bs d disjoint valid).val
    ∃ B : ℕ, 0 < B ∧ B ≤ 2^(bs.length*(b+2*((1+(domain bs).card)^d+1)^2)) ∧
      ∀ a ∈ out, ∃ z : ℤ, (z:ℚ) = (B:ℚ)*a.1 := by
  induction bs with
  | nil =>
    refine ⟨1,by decide,by simp,?_⟩
    intro a ha
    change a ∈ [(1,∅)] at ha
    simp only [List.mem_singleton] at ha
    subst a
    exact ⟨1,by norm_num⟩
  | cons h t ih =>
    obtain ⟨pair,tail⟩ := List.pairwise_cons.mp disjoint
    let vt := fun z (hz : z ∈ t) => valid z (List.mem_cons_of_mem _ hz)
    let rest := compressBlocks t d tail vt
    have vr := rest.property.2.1
    have within (p) (hp : p ∈ rest.val) : p.2 ⊆ coordinates t := by
      rw [coordinates_eq]
      exact KMeansSupport.possible_subset t (fun z hz => (vt z hz).2) _ (rest.property.2.2.1 p hp)
    have dis : Disjoint h.1 (coordinates t) := by
      rw [coordinates_eq]
      exact KMeansSupport.domain_disjoint t pair
    obtain ⟨DH,ph,capH,entriesH⟩ := leaf h (List.mem_cons_self ..)
    obtain ⟨DT,pt,capT,entriesT⟩ := ih tail vt (fun z hz => leaf z (List.mem_cons_of_mem _ hz))
    have vd := valid h (List.mem_cons_self ..)
    obtain ⟨Q,pq,cap,atoms⟩ := random_merge_width h.1 (coordinates t) dis d h.2 rest.val vd.1 vr vd.2 within
      DH DT _ _ ph pt capH capT entriesH entriesT
    have dom : domain (h::t) = h.1 ∪ coordinates t := (coordinates_eq (h::t)).symm
    have tailcard : (domain t).card ≤ (domain (h::t)).card := by
      rw [dom,←coordinates_eq t]
      exact Finset.card_le_card Finset.subset_union_right
    refine ⟨Q,pq,cap.trans ?_,atoms⟩
    rw [←dom]
    apply Nat.pow_le_pow_right (by decide)
    rw [List.length_cons,Nat.succ_mul t.length]
    have growth : t.length*(b+2*((1+(domain t).card)^d+1)^2) ≤
        t.length*(b+2*((1+(domain (h::t)).card)^d+1)^2) := by gcongr
    omega

#print axioms random_block_chain
end
end KMeansPivot
