import CountMass

namespace KMeansPhysicalCopies
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} {Δ : ℕ}

def outMass (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (h : Copy F Δ) : ℚ :=
  (outgoing A G h).card/(Δ:ℚ)

def imbalance (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) : ℚ :=
  ∑ h ∈ A, max (1-outMass A G h) 0

def heavyThreshold (b : ℚ) (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) : ℚ :=
  max 1 (b*imbalance A G)

theorem imbalance_nonneg (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) :
    0 ≤ imbalance A G := Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem degree_sum (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (deg : ∀ i ∈ A, (inbound A G i).card=Δ) :
    (∑ h ∈ A, (outgoing A G h).card) = A.card*Δ := by
  calc
    _ = ∑ h ∈ A, ∑ i ∈ A, if (i,h) ∈ G then 1 else 0 := by
      apply Finset.sum_congr rfl; intro h _; exact Finset.card_filter (fun i => (i,h) ∈ G) A
    _ = ∑ i ∈ A, (inbound A G i).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.card_filter (fun h => (i,h) ∈ G) A]
      congr 1
      ext h
      simp only [in_inbound,Finset.mem_filter]
    _ = _ := by simp [Finset.sum_congr rfl deg]

theorem outMass_total (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (dp : 0<Δ) (deg : ∀ i ∈ A, (inbound A G i).card=Δ) :
    (∑ h ∈ A, outMass A G h) = A.card := by
  simp only [outMass,← Finset.sum_div,← Nat.cast_sum]
  rw [degree_sum A G deg,Nat.cast_mul,mul_div_cancel_right₀ _ (by exact_mod_cast dp.ne')]

theorem imbalance_both (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (dp : 0<Δ) (deg : ∀ i ∈ A, (inbound A G i).card=Δ) :
    (∑ h ∈ A, max (outMass A G h-1) 0) = imbalance A G := by
  have split h : max (outMass A G h-1) 0 - max (1-outMass A G h) 0 = outMass A G h-1 := by
    by_cases small : outMass A G h ≤ 1
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
  have sum := Finset.sum_congr (s₁:=A) rfl (fun h _ => split h)
  simp only [Finset.sum_sub_distrib,outMass_total A G dp deg,Finset.sum_const,nsmul_eq_mul,mul_one,sub_self] at sum
  exact sub_eq_zero.mp sum

theorem unbalanced_sources (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (dp : 0<Δ) (deg : ∀ i ∈ A, (inbound A G i).card=Δ) :
    ((A \ balanced A G).card:ℚ) ≤ 2*Δ*imbalance A G := by
  let U := A \ balanced A G
  let fee := fun h => max (1-outMass A G h) 0 + max (outMass A G h-1) 0
  have dpos : (0:ℚ)<Δ := by exact_mod_cast dp
  have unit h (hh : h ∈ U) : 1 ≤ (Δ:ℚ)*fee h := by
    obtain ⟨ha,ne⟩ := Finset.mem_sdiff.mp hh
    have dn : (outgoing A G h).card ≠ Δ := fun eq => ne (Finset.mem_filter.mpr ⟨ha,eq⟩)
    have cancel : (Δ:ℚ)*outMass A G h = (outgoing A G h).card := by
      dsimp [outMass]; field_simp
    rcases lt_or_gt_of_ne dn with lo | hi
    · have step : (1:ℚ)+(outgoing A G h).card ≤ Δ := by exact_mod_cast (show 1+(outgoing A G h).card ≤ Δ by omega)
      have val : 1-outMass A G h ≤ fee h := (le_max_left ..).trans (le_add_of_nonneg_right (le_max_right _ _))
      nlinarith only [mul_le_mul_of_nonneg_left val dpos.le,cancel,step]
    · have step : (1:ℚ)+Δ ≤ (outgoing A G h).card := by exact_mod_cast (show 1+Δ ≤ (outgoing A G h).card by omega)
      have val : outMass A G h-1 ≤ fee h := (le_max_left ..).trans (le_add_of_nonneg_left (le_max_right _ _))
      nlinarith only [mul_le_mul_of_nonneg_left val dpos.le,cancel,step]
  have pay := Finset.sum_le_sum unit
  have all := Finset.sum_le_sum_of_subset_of_nonneg (f:=fee) (show U ⊆ A from Finset.sdiff_subset)
    (fun h _ _ => add_nonneg (le_max_right _ _) (le_max_right _ _))
  have fe : ∑ h ∈ A, fee h = 2*imbalance A G := by
    simp only [fee,Finset.sum_add_distrib,imbalance_both A G dp deg]
    change imbalance A G+imbalance A G = _; ring
  rw [fe] at all
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum] at pay
  nlinarith only [pay,mul_le_mul_of_nonneg_left all dpos.le]

/-- A graph-dependent threshold yields a size bound independent of the
instance. The factor four suffices in both the small and large cases. -/
theorem heavy_sites_bound (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (dp : 0<Δ) (deg : ∀ i ∈ A, (inbound A G i).card=Δ) (b : ℚ) (bp : 0<b) :
    ((heavy A G (heavyThreshold b A G)).card:ℚ) ≤ 4*Δ/b := by
  let B := heavyThreshold b A G
  let H := heavy A G B
  let D := imbalance A G
  have dpos : (0:ℚ)<Δ := by exact_mod_cast dp
  have d1 : (1:ℚ) ≤ Δ := by exact_mod_cast dp
  have B1 : 1 ≤ B := le_max_left ..
  have Bd : b*D ≤ B := le_max_right ..
  have mem h (hh : h ∈ H) : h ∈ A ∧ B < outMass A G h := by
    obtain ⟨ha,heavy⟩ := Finset.mem_filter.mp hh
    exact ⟨ha,(lt_div_iff₀ dpos).mpr heavy⟩
  have sub : H ⊆ A \ balanced A G := by
    intro h hh
    obtain ⟨ha,large⟩ := mem h hh
    refine Finset.mem_sdiff.mpr ⟨ha,?_⟩
    intro balanced
    have eq := (Finset.mem_filter.mp balanced).2
    have one : outMass A G h=1 := by rw [outMass,eq]; exact div_self dpos.ne'
    linarith
  by_cases small : B ≤ 2
  · have sh : (H.card:ℚ) ≤ (A \ balanced A G).card := by exact_mod_cast Finset.card_le_card sub
    apply (le_div_iff₀ bp).mpr
    have h := sh.trans (unbalanced_sources A G dp deg)
    nlinarith only [mul_le_mul_of_nonneg_right h bp.le,mul_le_mul_of_nonneg_left (Bd.trans small) dpos.le]
  · have per h (hh : h ∈ H) : B/2 ≤ max (outMass A G h-1) 0 :=
      (show B/2 ≤ outMass A G h-1 by linarith [(mem h hh).2]).trans (le_max_left ..)
    have fee := Finset.sum_le_sum per
    have all := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun h => max (outMass A G h-1) 0)
      (show H ⊆ A from fun h hh => (mem h hh).1) (fun _ _ _ => le_max_right _ _)
    rw [imbalance_both A G dp deg] at all
    simp only [Finset.sum_const,nsmul_eq_mul] at fee
    have cost : (H.card:ℚ)*(B/2) ≤ D := fee.trans all
    have Bpos : 0<B := by linarith
    have paid : (H.card:ℚ)*b ≤ 2 := by
      apply le_of_mul_le_mul_right (a:=B) _ Bpos
      nlinarith only [mul_le_mul_of_nonneg_right cost bp.le,Bd]
    apply (le_div_iff₀ bp).mpr
    linarith

#print axioms heavy_sites_bound
end
end KMeansPhysicalCopies
