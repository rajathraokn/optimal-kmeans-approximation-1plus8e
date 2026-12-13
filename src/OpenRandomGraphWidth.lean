import OpenRandomGraphLeafWidth
import PivotGraph
import OpenRandomTargetWidth
import OpenRandomBlockChain
namespace KMeansPivot
open KMeansSupport
open private KMeansPivot.rowBlock_eq from PivotGraph
open private KMeansRounding.edge_domain from RoundingLaws
noncomputable section

/-- Width of a returned graph atom as a function of its per-coordinate input bit widths. -/
theorem random_graph_width [LinearOrder I] [LinearOrder J] [LinearOrder (I × J)]
    (T : Finset I) (F : Finset J) (k b : ℕ) (q : I → J → ℚ)
    (bounds : ∀ i ∈ T, ∀ h ∈ F, 0 ≤ q i h ∧ q i h ≤ 1) (total : ∀ i ∈ T, ∑ h ∈ F, q i h=k)
    (bits : ∀ i ∈ T, ∀ h ∈ F, (q i h).den ≤ 2^b) :
    let out := (graph T F k q bounds total).val
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(T.card*(F.card*b+2*((1+T.card*F.card)^2+1)^2)) ∧
      ∀ a ∈ out, ∃ z : ℤ, (z:ℚ) = (D:ℚ)*a.1 := by
  let L := fun i => target F k (q i)
  let bs := (T.sort (· ≤ ·)).map (rowBlock F L)
  have size : bs.length = T.card := by simp [bs]
  have dom : domain bs = T ×ˢ F := by
    simp only [bs,KMeansPivot.rowBlock_eq,KMeansRounding.edge_domain,Finset.sort_toFinset]
  have pairs : (domain bs).card = T.card*F.card := by rw [dom,Finset.card_product]
  have leaf (a) (ha : a ∈ bs) : ∃ D : ℕ, 0 < D ∧ D ≤ 2^(F.card*b) ∧
      ∀ z ∈ a.2, ∃ v : ℤ, (v:ℚ) = (D:ℚ)*z.1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact random_graph_leaf_width i F k b q (bits i ((Finset.mem_sort _).mp hi))
  unfold graph jointGraph
  dsimp only
  generalize_proofs dis valid
  apply Exists.elim (random_block_chain bs 2 (F.card*b) _ _ leaf)
  intro D hD
  exact ⟨D,hD.1,by simpa only [size,pairs] using hD.2.1,hD.2.2⟩
#print axioms random_graph_width
end
end KMeansPivot
