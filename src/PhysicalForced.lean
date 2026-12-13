import PhysicalBounds
import PhysicalProbabilities

/-! Forced sites are first opened deterministically in the analysis;
the remaining triggered actions still come from the pre-round graph. -/
namespace KMeansPhysicalCopies
open KMeansSquared KMeansSupport KMeansRounding
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

def forcedPart (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) :=
  S.filter (fun i => i.1 ∈ forcedSites A G B)

def forcedActive (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) :=
  A ∪ (forcedSites A G B).biUnion (slots Δ)

def batchShadow (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ)
    (w : Sample F Δ) (price : F → ℝ) (a : ℝ) :=
  shadowNext A (S \ forcedPart A S G B) G B w price a

theorem batch_clear (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ)
    (w : Sample F Δ) (price : F → ℝ) (a : ℝ) (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G B) :
    batchShadow A S G B w price a=shadowNext A S G B w price a := by
  have empty : forcedPart A S G B=∅ := Finset.filter_false_of_mem clear
  simp [batchShadow,empty]

theorem residual_clear (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) :
    ∀ i ∈ S \ forcedPart A S G B, i.1 ∉ forcedSites A G B := by
  intro i hi h
  obtain ⟨old,keep⟩ := Finset.mem_sdiff.mp hi
  exact keep (Finset.mem_filter.mpr ⟨old,h⟩)

theorem forced_caps (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (radius : ℝ) (price : F → ℝ) (hd : 0 < Δ) (size : Δ ≤ A.card)
    (good : admissible A G) :
    let b := physicalCap A radius price
    let mid := physicalCap (forcedActive A G B) radius price
    let post := physicalCap (update A G B w) radius price
    post ≤ mid ∧ mid ≤ b ∧ ∀ s ∈ forcedSites A G B, mid ≤ price s := by
  have placed (s) (hs : s ∈ forcedSites A G B) : slots Δ s ⊆ forcedActive A G B := by
    intro i hi; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,hs,hi⟩)
  refine ⟨cap_mono _ _ _ _ hd ?_,cap_mono _ _ _ _ hd (fun _ hs => hs.trans Finset.subset_union_left),
    fun s hs => cap_full _ _ _ _ hd (placed s hs)⟩
  intro s full
  by_cases force : s ∈ forcedSites A G B
  · intro i hi
    apply (mem_next ..).mpr
    rw [reset_by_chosen]
    exact .inr (Finset.mem_union_left _ ((mem_slots _ _).mp hi ▸ force))
  · have pre : slots Δ s ⊆ A := by
      intro i hi
      rcases Finset.mem_union.mp (full hi) with old | forced
      · exact old
      obtain ⟨t,ht,atSite⟩ := Finset.mem_biUnion.mp forced
      exact (force (((mem_slots _ _).mp atSite).symm.trans ((mem_slots _ _).mp hi) ▸ ht)).elim
    exact (transition_valid A ∅ G B w size (Finset.empty_subset _) good).2.2 s pre

/-- Uniform deterministic contraction at the actual forced sites. -/
theorem forced_drop (A S : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (good : admissible A G) (mass : Δ ≤ A.card) (price : F → ℝ) (g m Bmin B R : ℝ)
    (hg : 0 < g) (hm : 0 ≤ m) (pos : 0 < Bmin) (hb : Bmin ≤ B) (hr : 0 ≤ R)
    (nn : ∀ s, 0 ≤ price s) (unit : oldMass g S ≤ 1) (touch : (forcedPart A S G clock.B).Nonempty) :
    let c := fun (i : Copy F Δ) => price i.1
    let b := physicalCap A R price
    let mid := physicalCap (forcedActive A G clock.B) R price
    let rem := S \ forcedPart A S G clock.B
    let Q := oldCost g c S+(1-oldMass g S)*b
    let κ := min 1 (Bmin*g/(1+1/g))
    0 < κ ∧ κ*Q ≤ frozenValue g m B b c S - frozenValue g m B mid c rem ∧
    mid ≤ oldCost g c S / g := by
  have cap := forced_caps A G clock.B (.inl ∅) R price clock.positive mass good
  have midpoint := (cap_range (forcedActive A G clock.B) R price hr nn).1
  have sub : forcedPart A S G clock.B ⊆ S := Finset.filter_subset ..
  have cf (i) (hi : i ∈ forcedPart A S G clock.B) :=
    cap.2.2 i.1 (Finset.mem_filter.mp hi).2
  obtain ⟨k,drop⟩ := forced_copy_contraction S (forcedPart A S G clock.B) (fun i => price i.1) g m Bmin B
    (physicalCap A R price) (physicalCap (forcedActive A G clock.B) R price)
    hg hm pos hb (fun i _ => nn i.1) sub touch cf unit midpoint cap.2.1
  refine ⟨k,drop,?_⟩
  obtain ⟨i,hi⟩ := touch
  apply (le_div_iff₀ hg).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (cf i hi) hg.le).trans (Finset.single_le_sum (s:=S)
    (fun j _ => mul_nonneg hg.le (nn j.1)) (sub hi))

/-- Union bound on the actual finite batch. With clear surviving sites,
only |S|Δ different possible actions can contribute. -/
theorem relevant_probability [SamplingOrder F] (A S : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (good : admissible A G) (live : S ⊆ A) (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G clock.B) :
    let L := (actionLaw A G clock good).atoms
    mean L (fun w => flag (relevantSet S A G (chosen A G clock.B w)).Nonempty) ≤
      ((S.card*Δ:ℕ):ℚ)*clock.p := by
  let L := (actionLaw A G clock good).atoms
  let Q := relevantSet S A G (possible A G clock.B)
  have valid : IsLaw L := ⟨(actionLaw A G clock good).nonneg,(actionLaw A G clock good).total⟩
  have charge w : flag (relevantSet S A G (chosen A G clock.B w)).Nonempty ≤
      ∑ e ∈ Q, flag (e ∈ chosen A G clock.B w) := by
    have nonneg e : 0 ≤ flag (e ∈ chosen A G clock.B w) := by unfold flag; split <;> norm_num
    by_cases h : (relevantSet S A G (chosen A G clock.B w)).Nonempty
    · obtain ⟨e,he⟩ := h
      obtain ⟨sel,rel⟩ := Finset.mem_filter.mp he
      have can : e ∈ Q := Finset.mem_filter.mpr ⟨chosen_possible A G clock.B w sel,rel⟩
      have weight := Finset.single_le_sum (fun e _ => nonneg e) can
      rw [show flag (e ∈ chosen A G clock.B w)=1 from if_pos sel] at weight
      rw [show flag (relevantSet S A G (chosen A G clock.B w)).Nonempty=1 from if_pos ⟨e,he⟩]; exact weight
    · rw [show flag (relevantSet S A G (chosen A G clock.B w)).Nonempty=0 from if_neg h]; exact Finset.sum_nonneg fun e _ => nonneg e
  have cmp := mean_mono L valid charge
  rw [mean_sum] at cmp
  have up (e) (he : e ∈ Q) := ((actual_action_moments A G clock good).1 e (Finset.mem_filter.mp he).1).2
  have total := Finset.sum_le_sum up
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  have count : (Q.card:ℚ) ≤ ((S.card*Δ:ℕ):ℚ) := by exact_mod_cast relevant_count A S G clock.B live good clear
  have rate : clock.p*(1+clock.φ)/2 ≤ clock.p := by
    linarith only [mul_le_mul_of_nonneg_left clock.boost.2 clock.nonnegative]
  exact cmp.trans (total.trans (mul_le_mul count rate (by nlinarith only [clock.nonnegative,mul_nonneg clock.nonnegative clock.boost.1]) (Nat.cast_nonneg _)))

#print axioms forced_drop
#print axioms relevant_probability
end
end KMeansPhysicalCopies
