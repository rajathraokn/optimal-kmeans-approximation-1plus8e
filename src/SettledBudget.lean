import JointSettlement

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansChordObjective KMeansSignedGrid KMeansStageA KMeansClipHandoff
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
local notation "I" => Id ι κ

theorem coordinate_targets (F : Finset ι) (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (e : I) (he : e ∈ coordinates F S owner) : targets S unit owner e ⊆ S := by
  rcases Finset.mem_union.mp he with group|extra
  · rcases Finset.mem_union.mp group with direct|pair
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp direct
      exact Finset.filter_subset _ _
    · obtain ⟨⟨s,t⟩,hp,rfl⟩ := Finset.mem_map.mp pair
      exact Finset.singleton_subset_iff.mpr (Finset.mem_product.mp hp).1
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp extra
    exact Finset.singleton_subset_iff.mpr hs

/-- Cost and raw opening count of the actual integral realization of the
three star families, obtained without assuming a settlement or a count budget. -/
theorem settled_budget (F : Finset ι) (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (y : Point ι) (γ : ℚ) (Δ k : ℕ) (dp : 0<Δ)
    (cap : ∑ i ∈ F,y i≤k) (contained : ∀ s ∈ S,unit s ⊆ F)
    (bundle : ∀ s ∈ S,pieces F owner (some s) ⊆ unit s) (one : ∀ s ∈ S,∑ i ∈ unit s,y i=1)
    (maps : ∀ i ∈ F,owner i ∈ S.insertNone)
    (nonneg : ∀ e ∈ coordinates F S owner,0≤wt unit owner y γ e)
    (c : ℚ) (lin : List (Marked κ (I × ℚ))) (ts : List (Marked κ (Term I)))
    (lsub : ∀ t ∈ lin,t.item.1 ∈ coordinates F S owner)
    (ssub : ∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ coordinates F S owner)
    (valid : ∀ t ∈ ts,0≤t.item.weight ∧ t.item.indices.Nodup ∧
      ∀ i ∈ t.item.indices,∀ j ∈ t.item.indices,0≤t.item.coeff i*t.item.coeff j) :
    let E := coordinates F S owner
    let D := targets S unit owner
    let β := weight (signed S unit owner)
    let q := fun i => (Δ:ℚ)*wt unit owner y γ i
    ∃ n : Counts I κ,n.valid E D q ∧
      markedValue c lin ts (n.coordinate D β q) ≤
          (aggregate (width β q) (markedBase c lin) (ts.map Marked.item)).eval (start β q) ∧
      rawMass F S owner Δ (fun i => n.opening (.direct i)) (incomingCount E n.activation) ≤
          k-γ*(∑ s ∈ S,deficit unit owner y s)+3/Δ := by
  let E := coordinates F S owner
  let q := fun i => (Δ:ℚ)*wt unit owner y γ i
  have dn : (0:ℚ)<Δ := by exact_mod_cast dp
  obtain ⟨n,validCounts,cost,counts⟩ := joint_settlement E S unit owner q c lin ts
    (fun i hi => mul_nonneg dn.le (nonneg i hi)) (coordinate_targets F S unit owner) lsub ssub valid
  refine ⟨n,validCounts,cost,?_⟩
  have raw := activation_raw_bound F S unit owner y γ Δ dp n.opening n.activation (markedBase c lin) (ts.map Marked.item)
    contained bundle one maps nonneg (fun _ _ _ _ _ h => False.elim (List.not_mem_nil h)) (by
      intro t ht
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ht
      exact valid m hm) counts
  change rawMass F S owner Δ _ _ ≤ _
  exact raw.le.trans (by linarith only [cap,show 3*(1/(Δ:ℚ))=3/Δ by ring])

#print axioms settled_budget
end KMeansStarPlan
