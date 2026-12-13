import PhysicalDrift
import PhysicalTimeAdvance
import PhysicalGenerator
import PhysicalTracked

/-! Conditional (19) for actual selected and forced updates at the
chosen graph and at the next exponential clock. -/
namespace KMeansPhysicalCopies
open KMeansSquared
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

theorem expect_shift {T : Type*} (L : KMeansHistory.Law T) (X Y : T → ℝ) :
    KMeansHistory.expect L X = KMeansHistory.expect L (fun w => X w-Y w)+KMeansHistory.expect L Y := by
  rw [← KMeansHistory.exp_add]
  apply congrArg; funext w; ring

theorem expect_offset {T : Type*} (L : KMeansHistory.Law T) (X : T → ℝ) (v : ℝ) :
    KMeansHistory.expect L X-v = KMeansHistory.expect L (fun w => X w-v) := by
  have cmp := expect_shift L X (fun _ => v)
  rw [KMeansHistory.exp_const] at cmp
  linarith

def collisionAllowance (Δ n : ℕ) (p φ R : ℝ) :=
  (38*R)*n*(((Δ:ℝ)^2*p^2 + p*φ)/2)+(3/2:ℝ)*(38*R)*(n:ℝ)^2*((5/2:ℝ)*p^2)

theorem conditional_drift [SamplingOrder F] (A S : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (good : admissible A G) (mass : Δ ≤ A.card) (live : S ⊆ A)
    (price : F → ℝ) (g R t η H : ℝ) (hg : 0 < g) (scale : g*(Δ:ℝ)=1)
    (hr : 0 ≤ R) (nn : ∀ s, 0 ≤ price s) (unit : oldMass g S ≤ 1) (near : ∀ i ∈ S, price i.1 ≤ R)
    (ht : 0 ≤ t) (hor : t+(clock.ℓ:ℝ) ≤ H) (hη : 0 < η) (hℓ : 0 < (clock.ℓ:ℝ))
    (tick : (clock.ℓ:ℝ) < tickLimit H η hη)
    (small : (13+1/g)*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ) + (62+η)*(clock.ℓ:ℝ) ≤
      min 1 ((4*Real.exp (-1))*g/(1+1/g))) :
    let ℓ := (clock.ℓ:ℝ)
    let p := (clock.p:ℝ)
    let c := fun (i : Copy F Δ) => price i.1
    let V := oldCost g c S
    let b := physicalCap A (25*R) price
    let B := KMeansClock.B (xclock t)
    let m := clockM t
    let K := fun w => batchShadow A S G clock.B w price (clockCoef t (oldMass g S))
    let cap := fun w => physicalCap (update A G clock.B w) (25*R) price
    KMeansHistory.expect (actionLaw A G clock good) (fun w => clockValue (t+ℓ) g (cap w) c (K w)) -
      clockValue t g b c S ≤
      ℓ*(clockSlope t (oldMass g S)*V+fullGenerator A S G price g m B b) +
      (η*ℓ*V+32*ℓ*V*((S.card*Δ:ℕ):ℝ)*p)+collisionAllowance Δ (S.card*Δ) p (clock.φ:ℝ) R := by
  let ℓ := (clock.ℓ:ℝ)
  let p := (clock.p:ℝ)
  let n : ℝ := ((S.card*Δ:ℕ):ℝ)
  let c := fun (i : Copy F Δ) => price i.1
  let V := oldCost g c S
  let y := oldMass g S
  let b := physicalCap A (25*R) price
  let B := KMeansClock.B (xclock t)
  let m := clockM t
  let a := 1+m+B*y
  let κ := min 1 ((4*Real.exp (-1))*g/(1+1/g))
  let gen := fullGenerator A S G price g m B b
  let Q := V+(1-y)*b
  let D := clockSlope t y*V
  let fee := η*ℓ*V+32*ℓ*V*n*p
  let Hc := collisionAllowance Δ (S.card*Δ) p (clock.φ:ℝ) R
  let L := actionLaw A G clock good
  let K := fun w => batchShadow A S G clock.B w price a
  let cap := fun w => physicalCap (update A G clock.B w) (25*R) price
  let pre := clockValue t g b c S
  let mid := fun w => clockValue t g (cap w) c (K w)
  let post := fun w => clockValue (t+ℓ) g (cap w) c (K w)
  rw [clock_formula]
  change KMeansHistory.expect L post - pre ≤ ℓ*(D+gen)+fee+Hc
  change 0 < ℓ at hℓ
  have p0 : 0 ≤ p := by dsimp only [p]; exact_mod_cast clock.nonnegative
  have φ0 : 0 ≤ (clock.φ:ℝ) := by exact_mod_cast clock.boost.1
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have y0 : 0 ≤ y := mul_nonneg hg.le (Nat.cast_nonneg _)
  have V0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg hg.le (nn i.1)
  have b0 := (cap_range A (25*R) price (by positivity) nn).1
  change 0 ≤ b at b0
  have vq : V ≤ Q := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr unit) b0)
  have Q0 := V0.trans vq
  have fee0 : 0 ≤ fee := by dsimp only [fee]; positivity
  have Hc0 : 0 ≤ Hc := by dsimp only [Hc,collisionAllowance]; positivity
  have ⟨m0,m8,bmin,b4⟩ := clock_ranges t ht
  have mrange : 0 ≤ m ∧ m ≤ 8 := ⟨m0,m8⟩
  have brange : 0 ≤ B ∧ B ≤ 4 := ⟨le_trans (by positivity) bmin,b4⟩
  have preF : pre = frozenValue g m B b c S := clock_frozen ..
  have midF (w) : mid w = frozenValue g m B (cap w) c (K w) := clock_frozen ..
  have add := expect_shift L post mid
  have means : KMeansHistory.expect L post-pre = KMeansHistory.expect L (fun w => post w-mid w)+
      (KMeansHistory.expect L mid-pre) := by linarith only [add]
  rw [means]
  rcases (forcedPart A S G clock.B).eq_empty_or_nonempty with empty | touch
  · have clear (i) (hi : i ∈ S) : i.1 ∉ forcedSites A G clock.B := by
      intro h
      have hold : i ∈ forcedPart A S G clock.B := Finset.mem_filter.mpr ⟨hi,h⟩
      simp only [empty,Finset.notMem_empty] at hold
    have marked (w) : K w = shadowNext A S G clock.B w price a := batch_clear _ _ _ _ _ _ _ clear
    have time : KMeansHistory.expect L (fun w => post w-mid w) ≤ ℓ*D+fee := by
      have move := clock_no_force A S G clock good live clear price g a (25*R) t η H hg.le nn unit ht hor hη hℓ tick
      dsimp only [post,mid]; simp_rw [marked]
      exact move.trans_eq (add_assoc ..)
    have same (w) : mid w-pre = frozenChange A S G clock.B price g m B R w := by
      rw [midF,preF,marked]; rfl
    have paid := frozen_no_force A S G clock good mass live price g m B R hg.le mrange brange hr nn unit near clear
    let score := actionScore A S G price g m B b
    let scoreSum := ∑ e ∈ relevantSet S A G (possible A G clock.B), score e
    let full := ∑ h ∈ A, score (h,none)
    have fullBd : scoreSum ≤ full := sum_scores_le_full A S G clock.B price g m B b hg.le brange.1 nn clear
    have coeff : p/2 = ℓ*g := by
      have rat : p*(Δ:ℝ)=2*ℓ := by dsimp only [p,ℓ]; exact_mod_cast clock.rate
      linarith only [congrArg (g*·) rat,congrArg (p*·) scale]
    have genEq : gen=g*full := (Finset.mul_sum A (fun h => score (h,none)) g).symm
    have before : KMeansHistory.expect L mid-pre ≤ ℓ*gen+Hc := by
      rw [expect_offset]; simp_rw [same]
      have paid' : KMeansHistory.expect L (frozenChange A S G clock.B price g m B R) ≤ p/2*scoreSum + Hc := by
        exact paid.trans_eq (add_assoc ..)
      apply paid'.trans
      rw [coeff,genEq,mul_assoc]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fullBd hg.le) hℓ.le) _
    linarith only [time,before]
  · have frozen := frozen_forced A S G clock good mass live price g m (4*Real.exp (-1)) B (25*R) hg mrange
      (by positivity) ⟨bmin,b4⟩ (by positivity) nn unit touch
    have before : KMeansHistory.expect L mid-pre ≤ ((13+1/g)*n*p-κ)*Q := by
      rw [funext midF,preF]
      exact frozen
    have coarse : KMeansHistory.expect L (fun w => post w-mid w) ≤ (16+η)*ℓ*V := by
      apply (KMeansHistory.exp_mono L _ (fun _ => (16+η)*ℓ*V) ?_).trans_eq (KMeansHistory.exp_const ..)
      intro w _
      have kk : K w.2 ⊆ S := by
        intro i hi; exact ((mem_old ..).mp (batch_lineage A S G clock.B w.2 price a hi)).1.1
      exact clock_movement_coarse (K w.2) S kk c g (cap w.2) t ℓ η H hg.le (fun i _ => nn i.1) unit ht hor hη hℓ tick
    have genLow : -(30*Q) ≤ gen := generator_lower A S G price g m B b hg.le mrange brange b0 nn live unit
      (fun i hi => (good i hi).1) scale
    have dLow : -(16*Q) ≤ D := by
      have h := mul_le_mul_of_nonneg_right (abs_le.mp (slope_bound t y ht ⟨y0,unit⟩)).1 V0
      change -(16*Q) ≤ clockSlope t y*V
      linarith only [h,vq]
    change (13+1/g)*n*p+(62+η)*ℓ ≤ κ at small
    have budget := mul_le_mul_of_nonneg_right small Q0
    have vtime := mul_le_mul_of_nonneg_left vq (show 0≤(16+η)*ℓ by positivity)
    have lowD := mul_le_mul_of_nonneg_left (add_le_add dLow genLow) hℓ.le
    have absorb : (16+η)*ℓ*Q+((13+1/g)*n*p-κ)*Q ≤ ℓ*(-(16*Q) + -(30*Q)) := by
      calc
        _ = (((13+1/g)*n*p+(62+η)*ℓ)*Q-κ*Q)+ℓ*(-(16*Q) + -(30*Q)) := by ring
        _ ≤ _ := add_le_of_nonpos_left (sub_nonpos.mpr budget)
    exact (add_le_add (coarse.trans vtime) before).trans
      ((absorb.trans lowD).trans ((le_add_of_nonneg_right fee0).trans (le_add_of_nonneg_right Hc0)))

#print axioms conditional_drift
end
end KMeansPhysicalCopies
