import PhysicalShadow

namespace KMeansPhysicalCopies
open KMeansSquared
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

theorem cap_range (A : Finset (Copy F Δ)) (R : ℝ) (price : F → ℝ)
    (hr : 0 ≤ R) (nn : ∀ s, 0 ≤ price s) :
    0 ≤ physicalCap A R price ∧ physicalCap A R price ≤ R := by
  constructor
  · apply Finset.le_min'
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | inImg
    · exact hr
    · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp inImg; exact nn s
  · exact Finset.min'_le _ _ (Finset.mem_insert_self ..)

theorem mass_mono {T : Type*} (g : ℝ) (hg : 0 ≤ g) {A S : Finset T} (sub : A ⊆ S) :
    oldMass g A ≤ oldMass g S :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card sub) hg

theorem cost_bounds {T : Type*} (S : Finset T) (g R : ℝ) (price : T → ℝ)
    (hg : 0 ≤ g) (hr : 0 ≤ R) (unit : oldMass g S ≤ 1) (prices : ∀ i ∈ S, 0 ≤ price i ∧ price i ≤ R) :
    0 ≤ oldCost g price S ∧ oldCost g price S ≤ R := by
  refine ⟨Finset.sum_nonneg fun i hi => mul_nonneg hg (prices i hi).1,?_⟩
  have cmp := Finset.sum_le_sum (s:=S) fun i hi => mul_le_mul_of_nonneg_left (prices i hi).2 hg
  simp only [Finset.sum_const,nsmul_eq_mul] at cmp
  unfold oldMass at unit
  unfold oldCost
  nlinarith only [cmp,mul_le_mul_of_nonneg_right unit hr]

theorem coefficient_range {T : Type*} (S : Finset T) (g m B : ℝ)
    (hg : 0 ≤ g) (hm : 0 ≤ m ∧ m ≤ 8) (hb : 0 ≤ B ∧ B ≤ 4) (unit : oldMass g S ≤ 1) :
    0 ≤ 1+m+B*oldMass g S ∧ 1+m+B*oldMass g S ≤ 13 := by
  have y0 : 0 ≤ oldMass g S := mul_nonneg hg (Nat.cast_nonneg _)
  constructor
  · linarith only [hm.1,mul_nonneg hb.1 y0]
  · linarith only [hm.2,hb.2,mul_le_mul_of_nonneg_left unit hb.1]

theorem potential_range {T : Type*} (S : Finset T) (g m B R b : ℝ) (price : T → ℝ)
    (hg : 0 ≤ g) (hm : 0 ≤ m ∧ m ≤ 8) (hb : 0 ≤ B ∧ B ≤ 4) (hr : 0 ≤ R)
    (unit : oldMass g S ≤ 1) (prices : ∀ i ∈ S, 0 ≤ price i ∧ price i ≤ R)
    (cap : 0 ≤ b ∧ b ≤ 25*R) : 0 ≤ frozenValue g m B b price S ∧ frozenValue g m B b price S ≤ 38*R := by
  have V := cost_bounds S g R price hg hr unit prices
  have a := coefficient_range S g m B hg hm hb unit
  have y0 : 0 ≤ oldMass g S := mul_nonneg hg (Nat.cast_nonneg _)
  have first := mul_le_mul a.2 V.2 V.1 (by norm_num)
  have second := mul_le_mul (show 1-oldMass g S ≤ 1 by linarith) cap.2 cap.1 (by norm_num)
  unfold frozenValue potential
  exact ⟨add_nonneg (mul_nonneg a.1 V.1) (mul_nonneg (sub_nonneg.mpr unit) cap.1),by linarith⟩

theorem score_bound (A S : Finset (Copy F Δ)) (G : Graph F Δ) (e : Action F Δ)
    (price : F → ℝ) (g m B R b : ℝ) (hg : 0 ≤ g) (hm : 0 ≤ m ∧ m ≤ 8) (hb : 0 ≤ B ∧ B ≤ 4)
    (hr : 0 ≤ R) (nn : ∀ s, 0 ≤ price s) (unit : oldMass g S ≤ 1)
    (near : ∀ i ∈ S, price i.1 ≤ R) (cap : 0 ≤ b ∧ b ≤ 25*R) :
    |actionScore A S G price g m B b e| ≤ 38*R := by
  let c := fun (i : Copy F Δ) => price i.1
  let a := 1+m+B*oldMass g S
  let E := chunk A G e
  let D := S ∩ E
  let Y := oldCost g c D
  let V := oldCost g c S
  let δ := oldMass g D
  let f := frozenValue g m B b c S
  have prices i (hi : i ∈ S) : 0 ≤ c i ∧ c i ≤ R := ⟨nn i.1,near i hi⟩
  have pre := potential_range S g m B R b c hg hm hb hr unit prices cap
  change 0 ≤ f ∧ f ≤ 38*R at pre
  have bounds := coefficient_range S g m B hg hm hb unit
  change 0 ≤ a ∧ a ≤ 13 at bounds
  by_cases inside : e.1 ∈ S
  · let K := S \ E
    let gain := fun i : Copy F Δ => g*max (price e.1.1-a*c i) 0
    have low : 0 ≤ ∑ i ∈ K, gain i :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg hg (le_max_right ..))
    have top := Finset.sum_le_sum (s:=K) (fun i _ =>
      mul_le_mul_of_nonneg_left (show max (price e.1.1-a*c i) 0 ≤ price e.1.1 from
        max_le (sub_le_self _ (mul_nonneg bounds.1 (nn i.1))) (nn _)) hg)
    simp only [Finset.sum_const,nsmul_eq_mul] at top
    have ky := (mass_mono g hg (Finset.sdiff_subset : K ⊆ S)).trans unit
    unfold oldMass at ky
    have high : ∑ i ∈ K, gain i ≤ price e.1.1 := by
      exact top.trans (by nlinarith only [mul_le_mul_of_nonneg_right ky (nn e.1.1)])
    simp only [actionScore,inside,if_true]
    change |price e.1.1-(∑ i ∈ K, gain i)-f| ≤ 38*R
    rw [abs_le]
    constructor <;> linarith only [pre.1,pre.2,low,high,near e.1 inside,hr]
  · have Dsub : D ⊆ S := Finset.inter_subset_left
    have δup := (mass_mono g hg Dsub).trans unit
    have δ0 : 0 ≤ δ := mul_nonneg hg (Nat.cast_nonneg _)
    change δ ≤ 1 at δup
    have dcost := cost_bounds D g R c hg hr δup (fun i hi => prices i (Dsub hi))
    have totals := cost_bounds S g R c hg hr unit prices
    have below : Y ≤ V := Finset.sum_le_sum_of_subset_of_nonneg Dsub
      (fun i _ _ => mul_nonneg hg (nn i.1))
    have Y0 : 0 ≤ Y := dcost.1
    have Yu : Y ≤ R := dcost.2
    have Vu : V ≤ R := totals.2
    have cap' : 0 ≤ min b (price e.1.1) ∧ min b (price e.1.1) ≤ 25*R :=
      ⟨le_min cap.1 (nn _),(min_le_left ..).trans cap.2⟩
    have Bδ := mul_le_mul hb.2 δup δ0 (by norm_num)
    have prod0 := mul_nonneg (mul_nonneg hb.1 δ0) (sub_nonneg.mpr below)
    have produ := mul_le_mul (show B*δ≤4 by linarith) (show V-Y≤R by linarith) (sub_nonneg.mpr below) (by norm_num)
    have yprod := mul_le_mul bounds.2 Yu Y0 (by norm_num)
    have cprod := mul_le_mul δup cap'.2 cap'.1 (by norm_num)
    simp only [actionScore,inside,if_false]
    change |δ*min b (price e.1.1)-a*Y-B*δ*(V-Y)| ≤ 38*R
    rw [abs_le]
    constructor <;> linarith only [cprod,yprod,produ,prod0,mul_nonneg δ0 cap'.1,mul_nonneg bounds.1 Y0,hr]

#print axioms score_bound
end
end KMeansPhysicalCopies
