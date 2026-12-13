import Accuracy
import ExactBudget

/-! Equations (31)–(33) with the actual squared cost of a physical leaf
and the probability of satisfying the additive count budget. -/
namespace KMeansAccuracy
open KMeansBudget
open scoped BigOperators Classical
noncomputable section

/-- Adding the per-client floor costs only ηL. Applying preparation
to that sum gives exactly the (1+η)^2 factor in (32). -/
theorem prepared_total (C : Finset I) (initial fractional : I → ℝ) (L floor η : ℝ)
    (nonneg : ∀ i ∈ C, 0 ≤ fractional i) (hη : 0 ≤ η) (hfloor : 0 ≤ floor)
    (lp : ∑ i ∈ C, fractional i ≤ L) (floorBudget : C.card*floor ≤ η*L)
    (prep : ∑ i ∈ C, initial i ≤ (1+η)*∑ i ∈ C, max (fractional i) floor) :
    ∑ i ∈ C, initial i ≤ (1+η)^2*L := by
  have term i (hi : i ∈ C) : max (fractional i) floor ≤ fractional i+floor :=
    max_le (by linarith) (by linarith only [nonneg i hi])
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib] at sum
  simp only [Finset.sum_const,nsmul_eq_mul] at sum
  have total : (∑ i ∈ C, max (fractional i) floor) ≤ (1+η)*L := by
    nlinarith only [sum,lp,floorBudget]
  have lift := mul_le_mul_of_nonneg_left total (by linarith : 0 ≤ 1+η)
  nlinarith only [lift,prep]

/-- Selecting a least-cost positive-mass count-feasible leaf produces the
additive-budget guarantee (33), from clientwise estimates and the grid. -/
theorem prepared_leaf {X : Type*} [PseudoMetricSpace X] (C F O : Finset X) (hO : O.Nonempty)
    (all good : Finset H) (wt : H → ℝ) (centers : H → Finset X)
    (active : ∀ h, (centers h).Nonempty) (initial fractional : X → ℝ)
    (L floor a ε d : ℝ) (c : ℕ) (hL : 0 ≤ L) (hfloor : 0 ≤ floor)
    (ha : 0 ≤ a) (hε : 0 < ε) (hd : 0 ≤ d) (d1 : d<1)
    (tol : ((a+d)*(1+d)^2+d^2)/(1-d) ≤ a+ε/2)
    (lp : ∑ j ∈ C, fractional j ≤ L) (opt : L ≤ squaredCost C O hO)
    (nonneg : ∀ j ∈ C, 0 ≤ fractional j)
    (grid : ∑ j ∈ C, initial j ≤ (1+d)*∑ j ∈ C, max (fractional j) floor)
    (floorBudget : C.card*floor ≤ d*L)
    (subset : good ⊆ all) (pos : ∀ h ∈ all, 0 ≤ wt h)
    (count : ∀ h ∈ good, centers h ⊆ F ∧ (centers h).card ≤ O.card+c)
    (mass : 1-d ≤ ∑ h ∈ good, wt h)
    (client : ∀ j ∈ C, ∑ h ∈ all, wt h*(radius (centers h) (active h) j)^2 ≤ (a+d)*initial j+d*floor) :
    ∃ h ∈ good, 0 < wt h ∧ centers h ⊆ F ∧ (centers h).card ≤ O.card+c ∧
      squaredCost C (centers h) (active h) ≤ (a+ε/2)*squaredCost C O hO := by
  let cost := fun h => squaredCost C (centers h) (active h)
  let B := ((a+d)*(1+d)^2+d^2)*L
  have aggregate := prepared_total C initial fractional L floor d nonneg hd hfloor lp floorBudget grid
  have sumClient := Finset.sum_le_sum client
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at sumClient
  have commute : ∑ h ∈ all, wt h*cost h = ∑ j ∈ C, ∑ h ∈ all, wt h*(radius (centers h) (active h) j)^2 := by
    dsimp [cost,squaredCost]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have exp : ∑ h ∈ all, wt h*cost h ≤ B := by
    rw [commute]; dsimp [B]
    nlinarith only [sumClient,mul_le_mul_of_nonneg_left aggregate (by positivity : 0 ≤ a+d),
      mul_le_mul_of_nonneg_left floorBudget hd]
  have budget : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨h,hh,wh,cb⟩ := KMeansAccumulation.exists_successful_leaf all good wt cost subset pos
    (fun h _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (1-d) B (by linarith) budget mass exp
  have t := mul_le_mul_of_nonneg_right tol hL
  have eq : B/(1-d)=(((a+d)*(1+d)^2+d^2)/(1-d))*L := by dsimp [B]; ring
  exact ⟨h,hh,wh,(count h hh).1,(count h hh).2,(cb.trans (eq ▸ t)).trans
    (mul_le_mul_of_nonneg_left opt (by positivity))⟩

#print axioms prepared_total
#print axioms prepared_leaf
end
end KMeansAccuracy
