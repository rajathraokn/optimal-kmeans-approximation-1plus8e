import PhysicalClock
import PhysicalForcedExpectation

namespace KMeansPhysicalCopies
open KMeansSquared KMeansRounding
open scoped BigOperators Classical
noncomputable section

def clockValue {T : Type*} (t g b : ℝ) (c : T → ℝ) (S : Finset T) :=
  clockCoef t (oldMass g S)*oldCost g c S+(1-oldMass g S)*b

theorem clock_frozen {T : Type*} (t g b : ℝ) (c : T → ℝ) (S : Finset T) :
    clockValue t g b c S = frozenValue g (clockM t) (KMeansClock.B (xclock t)) b c S := by
  dsimp only [clockValue,frozenValue,potential]
  rw [clock_formula]

theorem clock_movement {T : Type*} (S : Finset T) (c : T → ℝ) (g cap t ℓ η H : ℝ)
    (hg : 0 ≤ g) (nonneg : ∀ i ∈ S, 0 ≤ c i) (unit : oldMass g S ≤ 1) (ht : 0 ≤ t)
    (hor : t+ℓ ≤ H) (hη : 0 < η) (hℓ : 0 < ℓ) (tick : ℓ < tickLimit H η hη) :
    clockValue (t+ℓ) g cap c S - clockValue t g cap c S ≤
      ℓ*(clockSlope t (oldMass g S)*oldCost g c S)+η*ℓ*oldCost g c S := by
  have y0 : 0 ≤ oldMass g S := mul_nonneg hg (Nat.cast_nonneg _)
  have V0 : 0 ≤ oldCost g c S := Finset.sum_nonneg fun i hi => mul_nonneg hg (nonneg i hi)
  have cmp := (abs_le.mp ((clock_taylor H η hη).choose_spec.2 t (oldMass g S) ℓ ht hor y0 unit hℓ tick)).2
  have weighted := mul_le_mul_of_nonneg_right cmp V0
  unfold clockValue
  linarith only [weighted]

theorem clock_movement_coarse {T : Type*} (K S : Finset T) (sub : K ⊆ S) (c : T → ℝ) (g cap t ℓ η H : ℝ)
    (hg : 0 ≤ g) (nonneg : ∀ i ∈ S, 0 ≤ c i) (unit : oldMass g S ≤ 1) (ht : 0 ≤ t)
    (hor : t+ℓ ≤ H) (hη : 0 < η) (hℓ : 0 < ℓ) (tick : ℓ < tickLimit H η hη) :
    clockValue (t+ℓ) g cap c K - clockValue t g cap c K ≤ (16+η)*ℓ*oldCost g c S := by
  have ky := (mass_mono _ hg sub).trans unit
  have ky0 : 0 ≤ oldMass g K := mul_nonneg hg (Nat.cast_nonneg _)
  have move := clock_movement K c g cap t ℓ η H hg (fun i hi => nonneg i (sub hi)) ky ht hor hη hℓ tick
  have V0 : 0 ≤ oldCost g c K := Finset.sum_nonneg fun i hi => mul_nonneg hg (nonneg i (sub hi))
  have vm : oldCost g c K ≤ oldCost g c S := Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => mul_nonneg hg (nonneg i hi))
  have top := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_le.mp (slope_bound t _ ht ⟨ky0,ky⟩)).2 V0) hℓ.le
  calc
    _ ≤ _ := move
    _ ≤ (16+η)*ℓ*oldCost g c K := by linarith only [top]
    _ ≤ _ := mul_le_mul_of_nonneg_left vm (by positivity)

universe u
variable {F : Type u} {Δ : ℕ}

theorem clock_no_force [SamplingOrder F] (A S : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (good : admissible A G) (live : S ⊆ A) (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G clock.B)
    (price : F → ℝ) (g a radius t η H : ℝ) (hg : 0 ≤ g) (nn : ∀ s, 0 ≤ price s)
    (unit : oldMass g S ≤ 1) (ht : 0 ≤ t) (hor : t+(clock.ℓ:ℝ) ≤ H) (hη : 0 < η)
    (hℓ : 0 < (clock.ℓ:ℝ)) (tick : (clock.ℓ:ℝ) < tickLimit H η hη) :
    let c := fun (i : Copy F Δ) => price i.1
    let V := oldCost g c S
    let ℓ := (clock.ℓ:ℝ)
    let K := fun w => shadowNext A S G clock.B w price a
    let cap := fun w => physicalCap (update A G clock.B w) radius price
    KMeansHistory.expect (actionLaw A G clock good) (fun w => clockValue (t+ℓ) g (cap w) c (K w)-clockValue t g (cap w) c (K w))
      ≤ ℓ*(clockSlope t (oldMass g S)*V)+η*ℓ*V+32*ℓ*V*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ) := by
  let ℓ := (clock.ℓ:ℝ)
  let c := fun (i : Copy F Δ) => price i.1
  let V := oldCost g c S
  let cap := fun w => physicalCap (update A G clock.B w) radius price
  let K := fun w => shadowNext A S G clock.B w price a
  let move := fun w => clockValue (t+ℓ) g (cap w) c (K w)-clockValue t g (cap w) c (K w)
  let L := actionLaw A G clock good
  let seen := fun w => (relevantSet S A G (chosen A G clock.B w)).Nonempty
  have V0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg hg (nn i.1)
  have y0 : 0 ≤ oldMass g S := mul_nonneg hg (Nat.cast_nonneg _)
  let base := ℓ*(clockSlope t (oldMass g S)*V)+η*ℓ*V
  have per (w : Sample F Δ) : move w ≤ base+32*ℓ*V*(flag (seen w):ℝ) := by
    by_cases occ : seen w
    · have kk : K w ⊆ S := by
        intro i hi; exact ((mem_old ..).mp (shadow_sub_remain A S G clock.B w price a hi)).1.1
      have coarse := clock_movement_coarse (K w) S kk c g (cap w) t ℓ η H hg (fun i _ => nn i.1) unit ht hor hη hℓ tick
      have der := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (abs_le.mp (slope_bound t _ ht ⟨y0,unit⟩)).1 V0) hℓ.le
      rw [show flag (seen w)=1 from if_pos occ]
      simp only [Rat.cast_one,mul_one]
      dsimp only [base]
      apply coarse.trans
      change (16+η)*ℓ*V ≤ _
      linarith only [der]
    · have still : K w=S := shadow_empty A S G clock.B w price a live
        (fun i hi => (good i hi).2) clear (Finset.not_nonempty_iff_eq_empty.mp occ)
      rw [show flag (seen w)=0 from if_neg occ]
      simp only [Rat.cast_zero,mul_zero,add_zero]
      dsimp only [move]; rw [still]
      exact clock_movement S c g (cap w) t ℓ η H hg (fun i _ => nn i.1) unit ht hor hη hℓ tick
  have cmp := KMeansHistory.exp_mono L move (fun w => base+32*ℓ*V*(flag (seen w):ℝ)) (fun e _ => per e.2)
  rw [KMeansHistory.exp_add,KMeansHistory.exp_const,KMeansHistory.exp_mul] at cmp
  have valid : KMeansSupport.IsLaw L.atoms := ⟨L.nonneg,L.total⟩
  have ev := cast_mean L.atoms valid (fun w => flag (seen w))
  change KMeansHistory.expect L (fun w => (flag (seen w):ℝ)) = _ at ev
  rw [ev] at cmp
  have rat := relevant_probability A S G clock good live clear
  have prob : (KMeansSupport.mean L.atoms (fun w => flag (seen w)):ℝ) ≤ ((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ) := by
    exact_mod_cast (show KMeansSupport.mean L.atoms (fun w => flag (seen w)) ≤ ((S.card*Δ:ℕ):ℚ)*clock.p from rat)
  have scale := mul_le_mul_of_nonneg_left prob (show 0≤32*ℓ*V by positivity)
  change KMeansHistory.expect L move ≤ base+32*ℓ*V*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ)
  exact cmp.trans (add_le_add_right (scale.trans_eq (by ring)) base)

#print axioms clock_no_force
end
end KMeansPhysicalCopies
