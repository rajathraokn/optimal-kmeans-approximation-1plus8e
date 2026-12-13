import PhysicalClock
import PhysicalForced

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

end
end KMeansPhysicalCopies
