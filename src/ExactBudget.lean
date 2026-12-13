import BudgetSearch
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Composition of sparse restriction, sparse search, cost minimization and
exact padding. The pseudo-solution routine is the only algorithmic input.
Lengths count candidates and calls, not rational bit operations. -/
namespace KMeansBudget
open scoped BigOperators Classical
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

def pad (F S : Finset X) (k : ℕ) :=
  S ∪ ((F \ S).toList.take (k-S.card)).toFinset

omit [PseudoMetricSpace X] in
theorem pad_spec (F S : Finset X) (k : ℕ) (sub : S ⊆ F) (lo : S.card ≤ k) (hi : k ≤ F.card) :
    S ⊆ pad F S k ∧ pad F S k ⊆ F ∧ (pad F S k).card=k := by
  let P := ((F \ S).toList.take (k-S.card)).toFinset
  have pm {x : X} (h : x ∈ P) : x ∈ F \ S :=
    Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp h))
  have dis : Disjoint S P := Finset.disjoint_left.mpr fun _ hs hp => (Finset.mem_sdiff.mp (pm hp)).2 hs
  have pc : P.card=k-S.card := by
    rw [show P.card = _ from List.toFinset_card_of_nodup
      (List.Nodup.sublist (List.take_sublist _ _) (Finset.nodup_toList _)), List.length_take,
      Finset.length_toList,Finset.card_sdiff_of_subset sub,min_eq_left (by omega)]
  exact ⟨Finset.subset_union_left,Finset.union_subset sub (fun _ hp => (Finset.mem_sdiff.mp (pm hp)).1),
    (Finset.card_union_of_disjoint dis).trans (by omega)⟩

theorem good_restriction_with (E : Choices X) (L : Choices.Valid E) (C F O : Finset X) (hO : O.Nonempty) (sub : O ⊆ F)
    (run : Finset X → Finset X) (α η : ℝ) (hα : 25/9 ≤ α) (hη : 0 < η) (c : ℕ)
    (oracle : ∀ G ⊆ F, O ⊆ G → ∃ hT : (run G).Nonempty,
      run G ⊆ G ∧ (run G).card ≤ O.card+c ∧ squaredCost C (run G) hT ≤ α*squaredCost C O hO) (t : ℕ) (ht : 0 < t)
    (size : 5184*(c:ℝ)*(1+α+η) ≤ η*t) :
    ∃ w ∈ guesses (F.toList ×ˢ F.toList) t, (restricted F w).Nonempty ∧
      ∃ S ∈ Using.candidates E C (restricted F w) (run (restricted F w)) t c,
        S ⊆ F ∧ S.card ≤ O.card ∧ ∃ hs : S.Nonempty, squaredCost C S hs ≤ (α+η)*squaredCost C O hO := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  obtain ⟨_,w,hw,keep,spar⟩ := enumerated_sparse_instance C F O hO sub t ht
  let G := restricted F w
  have gF : G ⊆ F := Finset.filter_subset _ _
  obtain ⟨hT,hsub,nT,costT⟩ := oracle G gF keep
  let opt := squaredCost C O hO
  let M := (α+η)*opt
  let B := 5184*(opt/t+M/t)
  have nonneg : 0 ≤ opt := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have Bpos : 0 ≤ B := by
    have hh : 0 ≤ α+η := by linarith
    exact mul_nonneg (by norm_num) (add_nonneg (div_nonneg nonneg ht'.le)
      (div_nonneg (mul_nonneg hh nonneg) ht'.le))
  have budget : (c:ℝ)*B ≤ η*opt := by
    have eq : (c:ℝ)*B = (5184*(c:ℝ)*(1+α+η)*opt)/t := by dsimp [B,M]; ring
    rw [eq,div_le_iff₀ ht']
    nlinarith only [mul_le_mul_of_nonneg_right size nonneg]
  have deficit : (run G).card-O.card ≤ c := by omega
  have slack : squaredCost C (run G) hT+(((run G).card-O.card:ℕ):ℝ)*B ≤ M := by
    change squaredCost C (run G) hT ≤ α*opt at costT
    have d : ((((run G).card-O.card):ℕ):ℝ) ≤ c := by exact_mod_cast deficit
    dsimp only [M]
    linarith only [costT,budget,mul_le_mul_of_nonneg_right d Bpos,add_mul α η opt]
  have rbound : 25/9*opt ≤ M := mul_le_mul_of_nonneg_right (by linarith) nonneg
  obtain ⟨S,hm,hSF,card,hs,cost⟩ := Using.sparse_search E L C G O (run G) hO keep t c ht (opt/t) B M Bpos
    spar le_rfl rbound hT hsub nT slack
  exact ⟨w,hw,hO.mono keep,S,hm,Finset.Subset.trans hSF gF,card,hs,cost⟩

end
end KMeansBudget
