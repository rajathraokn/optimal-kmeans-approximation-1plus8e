import ExactFromRounds
import RationalAlgorithm
import PreparedAccuracy
import OpenRandomAcceptMargin
import OpenRandomRetryWork

namespace KMeansHistory
open KMeansBudget
open scoped BigOperators

/-- This predicate runs on a single sampled leaf. L is the rational dual
objective of the restricted LP and β is a fixed rational threshold. -/
def trialPass [DecidableEq X] (P : Plan X σ) (d : X → X → ℚ) (C G : Finset X)
    (k c : ℕ) (β L : ℚ) (u : σ) :=
  P.eligible G k c u && decide (rationalCost d C (P.centers u) ≤ β*L)

noncomputable def eventMass (law : Law σ) (event : σ → Bool) : ℝ :=
  expect law (fun u => if event u then 1 else 0)

theorem eventMass_bounds (l : Law σ) (e : σ → Bool) : 0 ≤ eventMass l e ∧ eventMass l e ≤ 1 := by
  constructor
  · rw [← exp_const l 0]
    exact exp_mono _ _ _ (fun a _ => by cases e a.2 <;> norm_num)
  · rw [← exp_const l 1]
    exact exp_mono _ _ _ (fun a _ => by cases e a.2 <;> norm_num)

/-- A rational certificate makes each successful restricted solve verifiable,
uniformly for every reference solution. -/
theorem trialPass_sound [DecidableEq X] (P : Plan X σ) (d : X → X → ℚ) (C G O : Finset X)
    (k c : ℕ) (β : ℚ) (bn : 0 ≤ β) (W : RestrictionWitness P d C G k c h) (u : σ)
    (pass : trialPass P d C G k c β (dualValue C G k W.α W.μ W.rent) u)
    (oG : O ⊆ G) (ko : O.card = k) (ne : O.Nonempty) :
    (P.centers u).Nonempty ∧ P.centers u ⊆ G ∧ (P.centers u).card ≤ k+c ∧
    rationalCost d C (P.centers u) ≤ β*rationalCost d C O := by
  obtain ⟨eligible,cost⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨a,b,c⟩ := of_decide_eq_true eligible
  exact ⟨a,b,c,(of_decide_eq_true cost).trans (mul_le_mul_of_nonneg_left
    (dual_correct d C G O k W.α W.μ W.rent W.checked oG ko.le ne) bn)⟩

/-- One draw from the reached law passes both rational tests with a fixed
positive margin as soon as the threshold β exceeds the conditional bound b. -/
theorem trialPass_mass [DecidableEq X] (P : Plan X σ) (d : X → X → ℚ) (C G : Finset X)
    (k c : ℕ) (β : ℚ) (b : ℝ) (bp : 0 < β) (hh : 0 ≤ h) (h1 : h < 1)
    (W : RestrictionWitness P d C G k c h)
    (value : 0 < dualValue C G k W.α W.μ W.rent)
    (tolerance : ((1+8/Real.exp 1+h)*(1+h)^2+h^2)/(1-h) ≤ b) :
    (1-h)*(1-b/(β:ℝ)) ≤ eventMass P.finalLaw
      (trialPass P d C G k c β (dualValue C G k W.α W.μ W.rent)) := by
  let L := dualValue C G k W.α W.μ W.rent
  let good := P.eligible G k c
  let pass := trialPass P d C G k c β L
  let price := fun u => rationalCost d C (P.centers u)
  let law := P.finalLaw
  let a := 1+8/Real.exp 1
  have lp : 0 < (L:ℝ) := by exact_mod_cast value
  have beta : 0 < (β:ℝ) := by exact_mod_cast bp
  have tail := count_tail P.startState P.step W.bad W.δ W.risk W.start_ok P.rounds W.escape
  have cov : 1 ≤ expect law (fun s => if good s then 1 else 0)+
      expect law (fun s => if W.bad P.rounds s then 1 else 0) := by
    rw [←exp_add]
    conv_lhs => rw [←exp_const law 1]
    apply exp_mono
    intro entry he
    cases b : W.bad P.rounds entry.2 with
    | false => simp [good,W.terminal entry he b,b]
    | true => cases good entry.2 <;> norm_num [b]
  have elig : 1-h ≤ eventMass law good := by
    change expect law _ ≤ _ at tail
    change _ ≤ expect law _
    linarith only [tail, cov, W.risk_budget]
  have clients := Finset.sum_le_sum (fun j hj => (W.client j hj).bound W.floor_nonneg)
  simp only [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at clients
  have total := KMeansAccuracy.prepared_total C W.initial W.frac (L:ℝ) W.floor h
    W.frac_nonneg hh W.floor_nonneg W.lp W.floor_bound W.grid
  have sum : expect law (fun u => (price u:ℝ)) =
      ∑ j ∈ C, expect law (fun u => (clientCost d j (P.centers u):ℝ)) := by
    dsimp only [price]
    simp_rw [cost_sum]
    exact exp_sum _ _ _
  have bound : expect law (fun u => (price u:ℝ)) ≤ (1-h)*b*L := by
    rw [sum]
    have tol := (div_le_iff₀ (sub_pos.mpr h1)).mp tolerance
    nlinarith only [clients,mul_le_mul_of_nonneg_left total (show 0 ≤ 1+8/Real.exp 1+h by positivity),
      mul_le_mul_of_nonneg_left W.floor_bound hh,mul_le_mul_of_nonneg_right tol lp.le]
  let T : ℝ := (β:ℝ)*L
  have compare : T * eventMass law good ≤ expect law (fun u => (price u:ℝ)) + T*eventMass law pass := by
    unfold eventMass
    rw [←exp_mul,←exp_mul,←exp_add]
    apply exp_mono
    intro entry _
    have nonneg : 0 ≤ (price entry.2:ℝ) := by exact_mod_cast rationalCost_nonneg d C (P.centers entry.2)
    by_cases ok : good entry.2 = true
    · by_cases cheap : price entry.2 ≤ β*L
      · have accepted : pass entry.2 = true := Bool.and_eq_true_iff.mpr ⟨ok,decide_eq_true cheap⟩
        simp [ok,accepted,nonneg]
      · have refused : pass entry.2 = false := by change (good entry.2 && decide (price entry.2 ≤ β*L)) = false; simp [cheap]
        have high : T ≤ (price entry.2:ℝ) := by dsimp [T]; exact_mod_cast (le_of_lt (lt_of_not_ge cheap))
        simpa [ok,refused] using high
    · have refused : pass entry.2 = false := by change (good entry.2 && _) = false; simp [ok]
      simp [ok,refused,nonneg]
  apply random_accept_margin h b β L (eventMass law good) _ beta lp elig
  change T*(_-_) ≤ _
  linarith only [compare,bound]

/-- Each physical round consumes exactly one draw from its conditional
transition law. With the finite-law interpretation this is the analyzed run. -/
def samplePath {M : Type u → Type v} [Monad M] {σ : Type u} (draw : Law σ → M σ)
    (s : σ) (step : ℕ → σ → Law σ) : ℕ → M σ
  | 0 => pure s
  | t+1 => do
    let x ← samplePath draw s step t
    draw (step t x)

def lawMonad : Monad Law where
  pure := start
  bind := bind

theorem samplePath_law (s : σ) (step : ℕ → σ → Law σ) (N : ℕ) :
    @samplePath Law lawMonad σ id s step N = run s step N := by
  induction N with
  | zero => rfl
  | succ N ih => change bind (@samplePath Law lawMonad σ id s step N) (step N) = _; rw [ih]; rfl

end KMeansHistory
