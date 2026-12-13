import PhysicalForced

namespace KMeansPhysicalCopies
open KMeansSquared KMeansSupport KMeansRounding
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

/-- The post-forcing random allowance is charged only if a residual
client-relevant action occurs. The estimate is uniform over the raw
out-degree and over the choice of heavy threshold. -/
theorem frozen_forced [SamplingOrder F] (A S : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (good : admissible A G) (mass : Δ ≤ A.card) (live : S ⊆ A)
    (price : F → ℝ) (g m Bmin B R : ℝ) (hg : 0 < g) (hm : 0 ≤ m ∧ m ≤ 8)
    (pos : 0 < Bmin) (hb : Bmin ≤ B ∧ B ≤ 4) (hr : 0 ≤ R) (nn : ∀ s, 0 ≤ price s)
    (unit : oldMass g S ≤ 1) (touch : (forcedPart A S G clock.B).Nonempty) :
    let c := fun (i : Copy F Δ) => price i.1
    let a := 1+m+B*oldMass g S
    let b := physicalCap A R price
    let Q := oldCost g c S+(1-oldMass g S)*b
    let κ := min 1 (Bmin*g/(1+1/g))
    let post := fun w => frozenValue g m B (physicalCap (update A G clock.B w) R price) c
      (batchShadow A S G clock.B w price a)
    KMeansHistory.expect (actionLaw A G clock good) post - frozenValue g m B b c S ≤
      ((13+1/g)*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ)-κ)*Q := by
  let c := fun (i : Copy F Δ) => price i.1
  let a := 1+m+B*oldMass g S
  let b := physicalCap A R price
  let Q := oldCost g c S+(1-oldMass g S)*b
  let κ := min 1 (Bmin*g/(1+1/g))
  let rem := S \ forcedPart A S G clock.B
  let mid := physicalCap (forcedActive A G clock.B) R price
  let midF := frozenValue g m B mid c rem
  let K := fun w => batchShadow A S G clock.B w price a
  let cap := fun w => physicalCap (update A G clock.B w) R price
  let post := fun w => frozenValue g m B (cap w) c (K w)
  let L := actionLaw A G clock good
  let seen := fun w => (relevantSet rem A G (chosen A G clock.B w)).Nonempty
  have remSub : rem ⊆ S := Finset.sdiff_subset
  have yrem := (mass_mono _ hg.le remSub).trans unit
  have clear := residual_clear A S G clock.B
  have cell (i : Copy F Δ) : 0 ≤ g*c i := mul_nonneg hg.le (nn i.1)
  have V0 : 0 ≤ oldCost g c S := Finset.sum_nonneg fun i _ => cell i
  have b0 : 0 ≤ b := (cap_range A R price hr nn).1
  have qv : oldCost g c S ≤ Q := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr unit) b0)
  have Q0 := V0.trans qv
  have H0 : 0 ≤ (13+1/g)*Q := by positivity
  obtain ⟨_,drop,mCap⟩ := forced_drop A S G clock good mass price g m Bmin B R hg hm.1 pos hb.1 hr nn unit touch
  change κ*Q ≤ frozenValue g m B b c S-midF at drop
  change mid ≤ oldCost g c S/g at mCap
  have m0 : 0 ≤ mid := (cap_range _ R price hr nn).1
  have coef := coefficient_range rem g m B hg.le hm ⟨pos.le.trans hb.1,hb.2⟩ yrem
  have midF0 : 0 ≤ midF := add_nonneg (mul_nonneg coef.1 (Finset.sum_nonneg fun i _ => cell i))
    (mul_nonneg (sub_nonneg.mpr yrem) m0)
  have per (w : Sample F Δ) : post w ≤ midF+((13+1/g)*Q)*(flag (seen w):ℝ) := by
    have capM : cap w ≤ mid := (forced_caps A G clock.B w R price clock.positive mass good).1
    by_cases occ : seen w
    · have kk : K w ⊆ S := by
        intro i hi
        have hp := shadow_sub_remain A rem G clock.B w price a hi
        exact remSub ((mem_old ..).mp hp).1.1
      have ky : oldMass g (K w) ≤ 1 := (mass_mono _ hg.le kk).trans unit
      have kn : 0 ≤ oldMass g (K w) := mul_nonneg hg.le (Nat.cast_nonneg _)
      have vc : oldCost g c (K w) ≤ oldCost g c S :=
        Finset.sum_le_sum_of_subset_of_nonneg kk (fun i _ _ => cell i)
      have coeff := coefficient_range (K w) g m B hg.le hm ⟨pos.le.trans hb.1,hb.2⟩ ky
      have c0 := (cap_range (update A G clock.B w) R price hr nn).1
      have one := mul_le_mul coeff.2 vc (Finset.sum_nonneg (fun i _ => cell i)) (by norm_num)
      have two := mul_le_mul (show 1-oldMass g (K w)≤1 by linarith) (capM.trans mCap) c0 (by norm_num)
      change frozenValue g m B (cap w) c (K w) ≤ _
      unfold frozenValue potential
      rw [show flag (seen w)=1 from if_pos occ]
      simp only [Rat.cast_one,mul_one]
      rw [div_eq_mul_inv] at two
      rw [one_div]
      calc
        _ ≤ 13*oldCost g c S+1*(oldCost g c S*g⁻¹) := add_le_add one two
        _ = (13+g⁻¹)*oldCost g c S := by ring
        _ ≤ (13+g⁻¹)*Q := mul_le_mul_of_nonneg_left qv (by positivity)
        _ ≤ _ := le_add_of_nonneg_left midF0
    · have still : K w=rem := shadow_empty A rem G clock.B w price a (remSub.trans live)
        (fun i hi => (good i hi).2) clear (Finset.not_nonempty_iff_eq_empty.mp occ)
      change frozenValue g m B (cap w) c (K w) ≤ _
      rw [still,show flag (seen w)=0 from if_neg occ]
      simp only [Rat.cast_zero,mul_zero,add_zero]
      exact add_le_add_right (mul_le_mul_of_nonneg_left capM (sub_nonneg.mpr yrem)) _
  have cmp := KMeansHistory.exp_mono L post (fun w => midF+((13+1/g)*Q)*(flag (seen w):ℝ)) (fun e _ => per e.2)
  rw [KMeansHistory.exp_add,KMeansHistory.exp_const,KMeansHistory.exp_mul] at cmp
  have valid : IsLaw L.atoms := ⟨L.nonneg,L.total⟩
  have realFlag := cast_mean L.atoms valid (fun w => flag (seen w))
  change KMeansHistory.expect L (fun w => (flag (seen w):ℝ)) = _ at realFlag
  rw [realFlag] at cmp
  have rawProb := relevant_probability A rem G clock good (remSub.trans live) clear
  have prob : (mean L.atoms (fun w => flag (seen w)):ℝ) ≤ ((rem.card*Δ:ℕ):ℝ)*(clock.p:ℝ) := by
    have rat : mean L.atoms (fun w => flag (seen w)) ≤ ((rem.card*Δ:ℕ):ℚ)*clock.p := rawProb
    exact_mod_cast rat
  have card : ((rem.card*Δ:ℕ):ℝ) ≤ ((S.card*Δ:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_right Δ (Finset.card_le_card remSub)
  have p0 : 0 ≤ (clock.p:ℝ) := by exact_mod_cast clock.nonnegative
  have risk := prob.trans (mul_le_mul_of_nonneg_right card p0)
  change KMeansHistory.expect L post-frozenValue g m B b c S ≤
    ((13+1/g)*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ)-κ)*Q
  have avg := cmp.trans (add_le_add_right (mul_le_mul_of_nonneg_left risk H0) midF)
  have rearr : ((13+1/g)*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ)-κ)*Q =
      ((13+1/g)*Q)*(((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ))-κ*Q := by ring
  rw [rearr]
  calc
    _ ≤ _ := sub_le_sub avg (le_sub_iff_add_le.mp drop)
    _ = _ := by ring

#print axioms frozen_forced
end
end KMeansPhysicalCopies
