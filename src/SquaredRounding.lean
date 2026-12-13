import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Local theorems for the finite-candidate metric k-means manuscript.
Equation numbers refer to metric_kmeans_1plus8e_proof.tex. -/

namespace KMeansSquared
open scoped BigOperators

/-- At one frozen clock, the squared-cost potential from (11). -/
def potential (m B y V cap : ℝ) : ℝ := (1 + m + B*y)*V + (1-y)*cap

/-- Equation (20) for actual finite sets of alive and forced copies.
The cost of each copy is its squared distance to this client. The cap after
opening lies below the cost of each forced copy. -/
theorem forced_opening_gain {ι : Type*} [DecidableEq ι]
    (alive forced : Finset ι) (c : ι → ℝ) (g m B b b' : ℝ)
    (hg : 0 < g) (hm : 0 ≤ m) (hB : 0 ≤ B)
    (hcost : ∀ i ∈ alive, 0 ≤ c i) (hsub : forced ⊆ alive)
    (hne : forced.Nonempty) (hcap : ∀ i ∈ forced, b' ≤ c i) :
    let mass := fun s : Finset ι => g * (s.card : ℝ)
    let cost := fun s : Finset ι => ∑ i ∈ s, g*c i
    B*g*cost alive + (1-mass alive)*(b-b') ≤
      potential m B (mass alive) (cost alive) b -
        potential m B (mass (alive \ forced)) (cost (alive \ forced)) b' := by
  let V := ∑ i ∈ alive, g*c i
  let Y := ∑ i ∈ forced, g*c i
  let y := g * (alive.card : ℝ)
  let δ := g * (forced.card : ℝ)
  have hc : ((alive \ forced).card : ℝ) + forced.card = alive.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hmass : g * ((alive \ forced).card : ℝ) = y - δ := by
    dsimp [y, δ]
    linarith only [congrArg (g * ·) hc]
  have hsum : (∑ i ∈ alive \ forced, g*c i) = V - Y := by
    exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)
  have hV : 0 ≤ V := Finset.sum_nonneg fun i hi => mul_nonneg hg.le (hcost i hi)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun i hi => mul_nonneg hg.le (hcost i (hsub hi))
  have hδ : g ≤ δ := by
    have hc1 : (1:ℝ) ≤ forced.card := by exact_mod_cast hne.card_pos
    simpa [δ] using mul_le_mul_of_nonneg_left hc1 hg.le
  have hleft : 0 ≤ y-δ := by rw [← hmass]; positivity
  have hcapY : δ*b' ≤ Y := by
    calc
      δ*b' = ∑ _i ∈ forced, g*b' := by simp [δ]; ring
      _ ≤ Y := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hcap i hi) hg.le
  change B*g*V + (1-y)*(b-b') ≤ potential m B y V b -
    potential m B (g * ((alive \ forced).card : ℝ)) (∑ i ∈ alive \ forced, g*c i) b'
  rw [hmass, hsum]
  unfold potential
  nlinarith only [hcapY, mul_nonneg hm hY, mul_nonneg hB (mul_nonneg hleft hY),
    mul_nonneg hB (mul_nonneg (sub_nonneg.mpr hδ) hV)]

/-- The uniform fraction of Q absorbed by the drop, including y = 1 or V = 0.
The copy bound g*b' ≤ V follows from the cost of one forced alive copy. -/
theorem forced_fraction (Bmin B g y V b b' : ℝ)
    (hg : 0 < g) (hBmin : 0 < Bmin) (hB : Bmin ≤ B)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hV : 0 ≤ V)
    (hb' : 0 ≤ b') (hcap : b' ≤ b) (hcopy : g*b' ≤ V) :
    let κ := min 1 (Bmin*g/(1+1/g))
    0 < κ ∧ κ * (V+(1-y)*b) ≤ B*g*V + (1-y)*(b-b') := by
  let κ := min 1 (Bmin*g/(1+1/g))
  have hden : 0 < 1+1/g := by positivity
  have hk : 0 < κ := lt_min (by norm_num) (div_pos (mul_pos hBmin hg) hden)
  have hk1 : κ ≤ 1 := min_le_left _ _
  have hkB : κ*(1+1/g) ≤ Bmin*g := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hbV : b' ≤ V/g := (le_div_iff₀ hg).mpr (by linarith only [hcopy, mul_comm g b'])
  have hD : 0 ≤ (1-y)*(b-b') := mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hcap)
  have hQ : V+(1-y)*b ≤ (1+1/g)*V + (1-y)*(b-b') := by
    rw [div_eq_mul_inv] at hbV
    rw [one_div]
    nlinarith only [hbV, mul_nonneg hy hb']
  constructor
  · exact hk
  · calc
      κ*(V+(1-y)*b) ≤ κ*((1+1/g)*V+(1-y)*(b-b')) :=
        mul_le_mul_of_nonneg_left hQ hk.le
      _ ≤ Bmin*g*V+(1-y)*(b-b') := by
        nlinarith only [mul_le_mul_of_nonneg_right hkB hV,
          mul_le_mul_of_nonneg_right hk1 hD]
      _ ≤ B*g*V+(1-y)*(b-b') := by
        gcongr

/-- The uniform forced-opening contraction, starting from the actual copy
sets. A single forced copy supplies the cap bound used in the scalar proof. -/
theorem forced_copy_contraction {ι : Type*} [DecidableEq ι]
    (alive forced : Finset ι) (c : ι → ℝ) (g m Bmin B b b' : ℝ)
    (hg : 0 < g) (hm : 0 ≤ m) (hBmin : 0 < Bmin) (hB : Bmin ≤ B)
    (hcost : ∀ i ∈ alive, 0 ≤ c i) (hsub : forced ⊆ alive)
    (hne : forced.Nonempty) (hcap : ∀ i ∈ forced, b' ≤ c i)
    (hy : g*(alive.card : ℝ) ≤ 1) (hb' : 0 ≤ b') (hmono : b' ≤ b) :
    let mass := fun s : Finset ι => g * (s.card : ℝ)
    let cost := fun s : Finset ι => ∑ i ∈ s, g*c i
    let κ := min 1 (Bmin*g/(1+1/g))
    0 < κ ∧ κ * (cost alive+(1-mass alive)*b) ≤
      potential m B (mass alive) (cost alive) b -
        potential m B (mass (alive \ forced)) (cost (alive \ forced)) b' := by
  obtain ⟨i, hi⟩ := hne
  have hn : ∀ j ∈ alive, 0 ≤ g*c j := fun j hj => mul_nonneg hg.le (hcost j hj)
  have hc : g*b' ≤ ∑ j ∈ alive, g*c j :=
    (mul_le_mul_of_nonneg_left (hcap i hi) hg.le).trans (Finset.single_le_sum hn (hsub hi))
  obtain ⟨hk, hfrac⟩ := forced_fraction Bmin B g (g*(alive.card : ℝ))
    (∑ j ∈ alive, g*c j) b b' hg hBmin hB (by positivity) hy (Finset.sum_nonneg hn)
    hb' hmono hc
  exact ⟨hk, hfrac.trans (forced_opening_gain alive forced c g m B b b' hg hm
    (hBmin.le.trans hB) hcost hsub ⟨i, hi⟩ hcap)⟩

/-- Exact bookkeeping for absorbing the ordinary actions and the signed
generator in the forced branch of (19). Both allowances use the same Q. -/
theorem absorb_forced_drift (before after expected generator κ Q step K₁ K₂ : ℝ)
    (hQ : 0 ≤ Q) (hstep : 0 ≤ step)
    (drop : κ*Q ≤ before-after) (ordinary : expected-after ≤ step*K₁*Q)
    (signedGenerator : -(K₂*Q) ≤ generator) (hsmall : step*(K₁+K₂) ≤ κ) :
    expected-before ≤ step*generator := by
  nlinarith only [drop, ordinary, mul_le_mul_of_nonneg_left signedGenerator hstep,
    mul_le_mul_of_nonneg_right hsmall hQ]

/-- The geometric upper bound used for external sources in (16). -/
def capEnvelope (d n τ s : ℝ) : ℝ :=
  (d+n)^2-s*(2*τ*n*(d+n)-τ^2*n^2)

/-- Equation (16) with the actual metric distances, and the normalization
(15) written without division so the case w = 1 is included. -/
theorem quadratic_external_cap {ι X : Type*} [PseudoMetricSpace X]
    (outside : Finset ι) (loc : ι → X) (j i : X) (q : ι → ℝ)
    (g y w n τ s b : ℝ) (hg : 0 ≤ g) (hwy : w ≤ y) (hy : y ≤ 1)
    (hq : ∀ h ∈ outside, 0 ≤ q h ∧ q h ≤ 1)
    (hmass : (∑ h ∈ outside, g*q h) = 1-w)
    (hmoment : (∑ h ∈ outside, g*q h^2) = (1-w)*s)
    (hradius : ∀ h ∈ outside, 0 < q h → dist i (loc h) ≤ (1-τ*q h)*n) :
    (∑ h ∈ outside, g*q h*min b ((dist j (loc h))^2)) ≤
       (1-y)*b + (y-w)*capEnvelope (dist j i) n τ s := by
  let d := dist j i
  let H := capEnvelope d n τ s
  let loss := 2*τ*n*(d+n)-τ^2*n^2
  have hcub (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
      u*(d+(1-τ*u)*n)^2 ≤ u*(d+n)^2-u^2*loss := by
    dsimp [loss]
    nlinarith only [mul_nonneg (sq_nonneg (τ*n*u)) (sub_nonneg.mpr hu1)]
  have geom (h) (hh : h ∈ outside) :
      g*q h*min b ((dist j (loc h))^2) ≤ (g*q h)*(d+n)^2-(g*q h^2)*loss := by
    obtain ⟨hl,hu⟩ := hq h hh
    rcases eq_or_lt_of_le hl with hz | hp
    · simp [← hz]
    have hd : dist j (loc h) ≤ d+(1-τ*q h)*n :=
      (dist_triangle j i (loc h)).trans (add_le_add_right (hradius h hh hp) d)
    have hsq : (dist j (loc h))^2 ≤ (d+(1-τ*q h)*n)^2 := by
      exact pow_le_pow_left₀ dist_nonneg hd 2
    have hmin := (min_le_right b ((dist j (loc h))^2)).trans hsq
    calc
      _ ≤ g*q h*(d+(1-τ*q h)*n)^2 :=
        mul_le_mul_of_nonneg_left hmin (mul_nonneg hg hl)
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left (hcub (q h) hl hu) hg]
  have hH : (∑ h ∈ outside, g*q h*min b ((dist j (loc h))^2)) ≤ (1-w)*H := by
    calc
      _ ≤ ∑ h ∈ outside, ((g*q h)*(d+n)^2-(g*q h^2)*loss) := Finset.sum_le_sum geom
      _ = (1-w)*H := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hmass, hmoment]
        dsimp [H, capEnvelope, loss]
        ring
  have hb : (∑ h ∈ outside, g*q h*min b ((dist j (loc h))^2)) ≤ (1-w)*b := by
    rw [← hmass, Finset.sum_mul]
    exact Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left
      (min_le_left _ _) (mul_nonneg hg (hq h hh).1)
  change _ ≤ (1-y)*b+(y-w)*H
  rcases le_total b H with hbH | hHb
  · exact hb.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hwy) (sub_nonneg.mpr hbH)])
  · exact hH.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hHb)])

#print axioms forced_opening_gain
#print axioms forced_fraction
#print axioms forced_copy_contraction
#print axioms absorb_forced_drift
#print axioms quadratic_external_cap
end KMeansSquared
