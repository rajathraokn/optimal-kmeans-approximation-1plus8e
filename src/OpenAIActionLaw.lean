import OpenAIIntegerAtoms
import OAI.Combinatorics.KMedian.Sparse.SparseBernoulliSubsets

namespace KMeansPhysicalCopies
open KMeansSupport OAI.MetricKMedian Finset
variable {E : Type*} [DecidableEq E] {n : ℕ}

private def mark {S : Finset E} (e : Fin n ≃ ↥S) (q : Fin n → Bool) : Finset E :=
  (univ.filter fun i => q i).map
    (e.toEmbedding.trans (⟨Subtype.val, Subtype.val_injective⟩ : ↥S ↪ E))

omit [DecidableEq E] in
private theorem mem_mark {S : Finset E} (e : Fin n ≃ ↥S) (q : Fin n → Bool) (i : Fin n) :
    (e i).val ∈ mark e q ↔ q i = true := by
  let f := e.toEmbedding.trans (⟨Subtype.val, Subtype.val_injective⟩ : ↥S ↪ E)
  change f i ∈ (univ.filter fun j => q j).map f ↔ _
  rw [mem_map']; simp

noncomputable def openAIActionLaw (S : Finset E) (e : Fin n ≃ ↥S) (p : E → ℚ)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (d : ℕ) : Law (Finset E) :=
  let μ := SparseBernoulli.run (d := d) (fun i => p (e i).val) (fun i => hp _ (e i).property) n
  (integerLawAtoms μ).map (fun a => (a.1, mark e a.2))

/-- The project only requires products for at most four marked actions.
The proof also works for an arbitrary fixed moment degree. -/
theorem openAIActionLaw_spec (S : Finset E) (e : Fin n ≃ ↥S) (p : E → ℚ)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (d : ℕ) :
    let M := openAIActionLaw S e p hp d
    IsLaw M ∧ M.length ≤ (1+S.card)^d+1 ∧
      ∀ H ⊆ S, H.card ≤ d → mean M (hit H) = ∏ j ∈ H, p j := by
  let f := e.toEmbedding.trans (⟨Subtype.val, Subtype.val_injective⟩ : ↥S ↪ E)
  let t (i : Fin n) := p (e i).val
  have ht (i : Fin n) := hp _ (e i).property
  let μ := SparseBernoulli.run (d := d) t ht n
  have valid := integerLawAtoms_valid μ
  have card : n = S.card := by simpa using Fintype.card_congr e
  dsimp only
  constructor
  · constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact valid.1 b hb
    · simpa only [openAIActionLaw, List.map_map,Function.comp_def] using valid.2
  constructor
  · simpa only [openAIActionLaw, List.length_map,integerLawAtoms,List.length_ofFn, ← card,
      Nat.add_comm 1 n] using (SparseBernoulli.run_spec (d:=d) t ht).1
  intro H hS hcard
  let U := univ.filter (fun i : Fin n => f i ∈ H)
  have covers : U.map f = H := by
    ext x; simp only [U,mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact hi
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective (⟨x,hS hx⟩ : ↥S)
      have eq : f i = x := congrArg Subtype.val hi
      exact ⟨i,eq ▸ hx,eq⟩
  have small : U.card ≤ d := by rwa [← covers, card_map] at hcard
  have flagEq (q : Fin n → Bool) : hit H (mark e q) = ∏ i ∈ U, SparseBernoulli.flag q i := by
    have mem : H ⊆ mark e q ↔ ∀ i ∈ U, q i = true := by
      rw [← covers]
      constructor
      · intro sub i hi
        exact (mem_mark e q i).mp (sub (mem_map.mpr ⟨i,hi,rfl⟩))
      · intro h x hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        exact (mem_mark e q i).mpr (h i hi)
    simp only [hit, SparseBernoulli.flag, Finset.prod_boole, mem]
    congr 1
  calc
    _ = mean (integerLawAtoms μ) (fun q => ∏ i ∈ U, SparseBernoulli.flag q i) := by
      simp only [mean,openAIActionLaw,List.map_map,Function.comp_def,flagEq]
      rfl
    _ = μ.moment (fun q => ∏ i ∈ U, SparseBernoulli.flag q i) := integerLawAtoms_mean _ _
    _ = ∏ i ∈ U, t i := SparseBernoulli.subset_moment t ht U small
    _ = _ := by rw [← covers, Finset.prod_map]; rfl

/-- The order and weights of the compact candidate masks emitted by the
integer generator agree exactly with this action law. -/
theorem openAIActionLaw_words (S : Finset E) (e : Fin n ≃ ↥S) (p : E → ℚ)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (d : ℕ) :
    (openAIActionLaw S e p hp d).map
      (fun a => (a.1, List.ofFn (fun j => decide ((e j).val ∈ a.2)))) =
      (integerLawAtoms (SparseBernoulli.run (d := d) (fun j => p (e j).val)
        (fun j => hp _ (e j).property) n)).map (fun a => (a.1, List.ofFn a.2)) := by
  simp only [openAIActionLaw,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro a _
  exact congrArg (Prod.mk a.1) (congrArg List.ofFn (funext fun j =>
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (mem_mark e a.2 j))))

#print axioms openAIActionLaw_words
#print axioms openAIActionLaw_spec
end KMeansPhysicalCopies
