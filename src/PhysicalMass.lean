import PhysicalImbalance

namespace KMeansPhysicalCopies
open KMeansRounding KMeansOpeningCount KMeansCountLaw
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} {Δ : ℕ}

theorem reset_slots (R : Finset F) : (R.biUnion (slots Δ)).card ≤ R.card*Δ :=
  Finset.card_biUnion_le.trans_eq (by simp)

theorem clean_disjoint (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (raw : Finset (Copy F Δ)) :
    (↑(balanceSelect A G raw) : Set (Copy F Δ)).PairwiseDisjoint (outgoing A G) := by
  intro i hi j hj ne
  obtain ⟨_,_,safe⟩ := Finset.mem_filter.mp hi
  obtain ⟨jb,jr,_⟩ := Finset.mem_filter.mp hj
  by_contra clash
  apply Finset.disjoint_left.mp safe jr
  simp only [conflicts,Finset.mem_filter,Finset.mem_erase]
  exact ⟨⟨ne.symm,jb⟩,clash⟩

theorem balanced_mass (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (B : ℚ) (raw : Finset (Copy F Δ)) :
    (nextActive A (eraseBalanced A G raw) (resetBalanced A G B raw)).card ≤
      A.card+Δ*(heavy A G B).card := by
  let S := balanceSelect A G raw
  let E := eraseBalanced A G raw
  let R := resetBalanced A G B raw
  have erased : E.card = S.card*Δ := by
    change (S.biUnion _).card = _
    rw [Finset.card_biUnion (clean_disjoint A G raw)]
    calc
      _ = ∑ _ ∈ S, Δ := Finset.sum_congr rfl fun h hh => (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2
      _ = _ := by simp
  have eA : E ⊆ A := by
    intro i hi
    obtain ⟨h,_,out⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp out).1
  have nR : R.card ≤ (heavy A G B).card + S.card :=
    Finset.card_image_le.trans (Finset.card_union_le _ _)
  have pay := Finset.card_sdiff_add_card_eq_card eA
  have new := (Finset.card_union_le (A \ E) (R.biUnion (slots Δ))).trans
    (Nat.add_le_add_left ((reset_slots R).trans (Nat.mul_le_mul_right Δ nR)) _)
  rw [Nat.add_mul,← erased] at new
  change ((A \ E) ∪ R.biUnion (slots Δ)).card ≤ _
  rw [Nat.mul_comm Δ]
  omega

def ordinary (S : Finset (Action F Δ)) := S.filter fun e => e.2=none
def unitCharge (e : Action F Δ) : ℝ := if e.2=none then 1 else 0

theorem unbalanced_heavy (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (B : ℚ)
    (e : Action F Δ) (he : e ∈ unbalanced A G B) (ch : e.2 ≠ none) : e.1 ∈ heavy A G B := by
  obtain ⟨h,_,inS⟩ := Finset.mem_biUnion.mp he
  by_cases hv : h ∈ heavy A G B
  · rw [if_pos hv] at inS
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp inS
    exact hv
  · rw [if_neg hv,Finset.mem_singleton] at inS
    exact (ch (inS ▸ rfl)).elim

theorem unbalanced_mass (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (dp : 0<Δ) (B : ℚ) (raw : Finset (Action F Δ)) :
    let S := raw ∩ unbalanced A G B
    let g : ℝ := 1/Δ
    g*((nextActive A (eraseUnbalanced A G B raw) (resetUnbalanced A G B raw)).card:ℝ)-g*A.card ≤
      (heavy A G B).card + score unitCharge (fun e => g*(chunk A G e).card) (overlap g (chunk A G)) S := by
  let S := raw ∩ unbalanced A G B
  let R := resetUnbalanced A G B raw
  let H := heavy A G B
  have sub : R ⊆ H.image Prod.fst ∪ (ordinary S).image (fun e => e.1.1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with forced | trig
    · exact Finset.mem_union_left _ forced
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp trig
      by_cases norm : e.2=none
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,norm⟩))
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (unbalanced_heavy A G B e (Finset.mem_inter.mp he).2 norm))
  have nR : R.card ≤ H.card+(ordinary S).card := (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have resetBound : (R.biUnion (slots Δ)).card ≤ (H.card+(ordinary S).card)*Δ :=
    (reset_slots R).trans (Nat.mul_le_mul_right Δ nR)
  have unit : (∑ e ∈ S, unitCharge e) = ((ordinary S).card:ℝ) := by
    simp only [unitCharge,ordinary,Finset.sum_boole]
  have dpR : (0:ℝ)<Δ := by exact_mod_cast dp
  apply mass_change (1/(Δ:ℝ)) (by positivity) A _ S (chunk A G) unitCharge (H.card:ℝ)
  · intro e _ i hi
    cases e with
    | mk h t => cases t with
      | none => exact (Finset.mem_filter.mp hi).1
      | some z => exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1
  · rw [unit,one_div,inv_mul_eq_div,div_le_iff₀ dpR]
    exact_mod_cast resetBound

#print axioms balanced_mass
#print axioms unbalanced_mass
end
end KMeansPhysicalCopies
