import PhysicalMass
import PhysicalRound

namespace KMeansPhysicalCopies
open KMeansOpeningCount
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} {Δ : ℕ}

def emitted (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (h : Copy F Δ) : Finset (Action F Δ) :=
  if h ∈ heavy A G B then (outgoing A G h).image (fun i => (h,some i)) else {(h,none)}

theorem emitted_src (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (h : Copy F Δ) (e : Action F Δ)
    (he : e ∈ emitted A G B h) : e.1=h := by
  unfold emitted at he
  split_ifs at he
  · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp he; rfl
  · exact congrArg Prod.fst (Finset.mem_singleton.mp he)

theorem emitted_sum (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (f : Action F Δ → ℝ) :
    (∑ e ∈ unbalanced A G B, f e) = ∑ h ∈ A \ balanced A G, ∑ e ∈ emitted A G B h, f e := by
  apply Finset.sum_biUnion
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro e hi hj
  exact ne ((emitted_src _ _ _ _ _ hi).symm.trans (emitted_src _ _ _ _ _ hj))

def chunkMass (A : Finset (Copy F Δ)) (G : Graph F Δ) (e : Action F Δ) : ℝ :=
  (chunk A G e).card/(Δ:ℝ)

theorem emitted_mass (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (h : Copy F Δ) :
    (∑ e ∈ emitted A G B h, chunkMass A G e) = (outMass A G h:ℝ) := by
  by_cases hv : h ∈ heavy A G B
  · simp only [emitted,if_pos hv]
    rw [Finset.sum_image]
    · have eq i (hi : i ∈ outgoing A G h) : chunk A G (h,some i)={i} := by
        change outgoing A G h ∩ {i} = _
        exact Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hi)
      simp only [chunkMass,Finset.sum_congr rfl (fun i hi => congrArg (fun s : Finset (Copy F Δ) => (s.card:ℝ)/(Δ:ℝ)) (eq i hi)),
        Finset.card_singleton,Nat.cast_one,Finset.sum_const,nsmul_eq_mul,outMass,Rat.cast_div,Rat.cast_natCast]
      ring
    · intro i _ j _ eq; exact Option.some.inj (congrArg Prod.snd eq)
  · simp [emitted,hv,chunkMass,chunk,outMass]

theorem emitted_charge (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (h : Copy F Δ) :
    (∑ e ∈ emitted A G B h, unitCharge e) ≤ 1 := by
  by_cases hv : h ∈ heavy A G B
  · have zero e (he : e ∈ emitted A G B h) : unitCharge e=0 := by
      rw [emitted,if_pos hv] at he
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp he
      simp [unitCharge]
    rw [Finset.sum_eq_zero zero]; norm_num
  · rw [emitted,if_neg hv,Finset.sum_singleton]; simp only [unitCharge,if_true,le_refl]

theorem mass_unbalanced (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (dp : 0<Δ)
    (deg : ∀ i ∈ A, (inbound A G i).card=Δ) :
    (∑ e ∈ unbalanced A G B, chunkMass A G e) = ((A \ balanced A G).card:ℝ) := by
  rw [emitted_sum]
  simp_rw [emitted_mass]
  have sub : balanced A G ⊆ A := Finset.filter_subset _ _
  have split := Finset.sum_sdiff (f:=fun h => (outMass A G h:ℝ)) sub
  have bal h (hh : h ∈ balanced A G) : (outMass A G h:ℝ)=1 := by
    have eq := (Finset.mem_filter.mp hh).2
    rw [outMass,eq,div_self (by exact_mod_cast dp.ne')]; norm_num
  rw [Finset.sum_congr rfl bal] at split
  have all : (∑ h ∈ A, (outMass A G h:ℝ)) = A.card := by exact_mod_cast outMass_total A G dp deg
  have card : ((A \ balanced A G).card:ℝ)+(balanced A G).card=A.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  simp only [all,Finset.sum_const,nsmul_eq_mul,mul_one] at split
  linarith only [split,card]

theorem event_weight_sum (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (dp : 0<Δ)
    (deg : ∀ i ∈ A, (inbound A G i).card=Δ) :
    (∑ e ∈ unbalanced A G B, (unitCharge e+chunkMass A G e)) ≤ 4*Δ*(imbalance A G:ℝ) := by
  rw [Finset.sum_add_distrib,mass_unbalanced A G B dp deg,emitted_sum]
  have pay := Finset.sum_le_sum (s:=A \ balanced A G) (fun h _ => emitted_charge A G B h)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at pay
  have groups : ((A \ balanced A G).card:ℝ) ≤ 2*Δ*(imbalance A G:ℝ) := by exact_mod_cast unbalanced_sources A G dp deg
  linarith only [pay,groups]

/-- The expected linear contribution, including boosted heavy singleton
chunks and ordinary proposals. This uses the realized graph's imbalance. -/
theorem signed_linear (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ : ℚ) (dp : 0<Δ)
    (p0 : 0≤p) (φ0 : 0≤φ) (deg : ∀ i ∈ A, (inbound A G i).card=Δ) :
    (∑ e ∈ unbalanced A G B, (triggerProb A G p φ e:ℝ)*(unitCharge e-chunkMass A G e)) ≤
      -(p:ℝ)*φ*(imbalance A G:ℝ) := by
  let P (h : Copy F Δ) : ℝ := if Δ < (outgoing A G h).card then (p:ℝ)*(1+φ) else p
  let fee (h : Copy F Δ) := P h*(1-(outMass A G h:ℝ))
  have pR : (0:ℝ)≤p := by exact_mod_cast p0
  have φR : (0:ℝ)≤φ := by exact_mod_cast φ0
  have dR : (0:ℝ)<Δ := by exact_mod_cast dp
  have sourceBound h : (∑ e ∈ emitted A G B h, (triggerProb A G p φ e:ℝ)*(unitCharge e-chunkMass A G e)) ≤ fee h := by
    have rate e (he : e ∈ emitted A G B h) : (triggerProb A G p φ e:ℝ)=P h := by
      simp only [triggerProb,emitted_src A G B h e he,P]
      split <;> push_cast <;> rfl
    simp_rw [Finset.sum_congr rfl (fun e he => congrArg (fun x : ℝ => x*(unitCharge e-chunkMass A G e)) (rate e he))]
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,emitted_mass]
    have pos : 0 ≤ P h := by dsimp [P]; split <;> positivity
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (emitted_charge A G B h) _) pos
  have full h : fee h =
      (p:ℝ)*(1-(outMass A G h:ℝ))-(p:ℝ)*φ*max ((outMass A G h:ℝ)-1) 0 := by
    have ratio : (outMass A G h:ℝ) = ((outgoing A G h).card:ℝ)/(Δ:ℝ) := by simp [outMass]
    by_cases large : Δ < (outgoing A G h).card
    · have gt : 1<(outMass A G h:ℝ) := by rw [ratio,one_lt_div dR]; exact_mod_cast large
      simp only [fee,P,if_pos large,max_eq_left (sub_nonneg.mpr gt.le)]; ring
    · have le : (outMass A G h:ℝ) ≤ 1 := by rw [ratio,div_le_one dR]; exact_mod_cast le_of_not_gt large
      simp [fee,P,large,max_eq_right (sub_nonpos.mpr le)]
  have sum : (∑ h ∈ A \ balanced A G, fee h) = ∑ h ∈ A, fee h := by
    apply Finset.sum_subset Finset.sdiff_subset
    intro h ha out
    have hb : h ∈ balanced A G := by by_contra hb; exact out (Finset.mem_sdiff.mpr ⟨ha,hb⟩)
    have eq := (Finset.mem_filter.mp hb).2
    have one : outMass A G h=1 := by rw [outMass,eq]; exact div_self (by exact_mod_cast dp.ne')
    simp [fee,one]
  rw [emitted_sum]
  apply (Finset.sum_le_sum (fun h _ => sourceBound h)).trans
  rw [sum,Finset.sum_congr rfl (fun h _ => full h),Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib]
  have mass : (∑ h ∈ A, (outMass A G h:ℝ)) = A.card := by exact_mod_cast outMass_total A G dp deg
  have excess : (∑ h ∈ A, max ((outMass A G h:ℝ)-1) 0) = (imbalance A G:ℝ) := by exact_mod_cast imbalance_both A G dp deg
  simp [mass,excess]

#print axioms event_weight_sum
#print axioms signed_linear
end
end KMeansPhysicalCopies
