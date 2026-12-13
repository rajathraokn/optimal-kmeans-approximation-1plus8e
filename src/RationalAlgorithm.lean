import ExactFromRounds
import RationalBudget

namespace KMeansHistory
open KMeansBudget

def restrictedSelection [LinearOrder X] (C G : Finset X) (k : ℕ) (select : Finset X → Finset X) : Finset X :=
  if G.card ≤ k then G
  else if C ⊆ G ∧ C.card ≤ k then orderedPad G C k
  else select G

def restrictedSolve [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k c : ℕ)
    (P : Finset X → Plan X σ) : Finset X :=
  restrictedSelection C G k (fun A => (P A).selected d C A k c)

def rationalAlgorithm [LinearOrder X] (d : X → X → ℚ) (C F : Finset X)
    (k t c : ℕ) (P : Finset X → Plan X σ) :=
  qExact d C F (fun G => restrictedSolve d C G k c P) k t c

theorem cost_zero_of_covers [DecidableEq X] [PseudoMetricSpace X] (d : X → X → ℚ)
    (m : ∀ i j, (d i j:ℝ) = dist i j) (C S : Finset X) (n : S.Nonempty) (sub : C ⊆ S) :
    rationalCost d C S = 0 := by
  have z : squaredCost C S n = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have low : radius S n j ≤ dist j j := radius_le _ _ _ _ (sub hj)
    rw [dist_self] at low
    have nn : 0 ≤ radius S n j := dist_nonneg
    rw [le_antisymm low nn]; norm_num
  have := (rationalCost_eq d m C S n).trans z
  exact_mod_cast this

/-- On genuine metrics the easy test characterizes every exact zero
instance, including empty clients. -/
theorem covers_of_cost_zero [DecidableEq X] [MetricSpace X] (d : X → X → ℚ)
    (m : ∀ i j, (d i j:ℝ) = dist i j) (C S : Finset X) (n : S.Nonempty)
    (z : rationalCost d C S = 0) : C ⊆ S := by
  have zz : squaredCost C S n = 0 := by rw [← rationalCost_eq d m, z]; norm_num
  intro j hj
  have single := Finset.single_le_sum (s:=C) (f:=fun i => (radius S n i)^2) (fun _ _ => sq_nonneg _) hj
  change _ ≤ squaredCost C S n at single
  rw [zz] at single
  have zero : radius S n j = 0 := eq_zero_of_pow_eq_zero (le_antisymm single (sq_nonneg _))
  obtain eq : j = nearest S n j := dist_eq_zero.mp zero
  rw [eq]; exact nearest_mem S n j

theorem rational_from_selection [LinearOrder X] [PseudoMetricSpace X]
    (d : X → X → ℚ) (m : ∀ i j, (d i j:ℝ) = dist i j) (C F O : Finset X)
    (k c t : ℕ) (ε : ℝ) (he : 0 < ε)
    (ht : 0<t) (depth : 5184*(c:ℝ)*(1+(1+8/Real.exp 1+ε/2)+ε/2) ≤ (ε/2)*t)
    (select : Finset X → Finset X)
    (w : ∀ G ⊆ F, k < G.card → ¬(C ⊆ G ∧ C.card ≤ k) → O ⊆ G →
      (select G).Nonempty ∧ select G ⊆ G ∧ (select G).card≤k+c ∧
      (rationalCost d C (select G):ℝ)≤(1+8/Real.exp 1+ε/2)*(rationalCost d C O:ℝ))
    (oF : O ⊆ F) (no : O.Nonempty) (ko : O.card=k) :
    let S := qExact d C F (fun G => restrictedSelection C G k select) k t c
    S ⊆ F ∧ S.card=k ∧ S.Nonempty ∧ (rationalCost d C S:ℝ) ≤
      (1+8/Real.exp 1+ε)*(rationalCost d C O:ℝ) := by
  let a := 1+8/Real.exp 1
  let α := a+ε/2
  have ha : 25/9 ≤ α := by
    have b : (2:ℝ) ≤ 8/Real.exp 1 :=
      (le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_lt_d9])
    dsimp [α,a]; linarith
  have one : (1:ℝ) ≤ α := (by norm_num : (1:ℝ) ≤ 25/9).trans ha
  have alphaNN : 0 ≤ α := (by norm_num : (0:ℝ) ≤ 1).trans one
  have p := qExact_bound d m C F O oF no k c t ko α (ε/2) ha (by linarith) ht depth
    (fun G => restrictedSelection C G k select) (by
      intro G gF oG
      have gk : k ≤ G.card := ko ▸ Finset.card_le_card oG
      have nn : (0:ℝ) ≤ rationalCost d C O := by exact_mod_cast rationalCost_nonneg d C O
      by_cases small : G.card ≤ k
      · have eq := Finset.eq_of_subset_of_card_le oG (ko ▸ small)
        simp only [restrictedSelection,if_pos small]
        subst G
        refine ⟨no,Finset.Subset.rfl,by omega,?_⟩
        nlinarith only [mul_nonneg (sub_nonneg.mpr one) nn]
      · simp only [restrictedSelection,if_neg small]
        by_cases cover : C ⊆ G ∧ C.card ≤ k
        · rw [if_pos cover]
          obtain ⟨keep,sub,size⟩ := orderedPad_spec G C k cover.1 cover.2 gk
          have n : (orderedPad G C k).Nonempty := Finset.card_pos.mp (by rw [size,← ko]; exact Finset.card_pos.mpr no)
          refine ⟨n,sub,by omega,?_⟩
          rw [cost_zero_of_covers d m C _ n keep,Rat.cast_zero]
          exact mul_nonneg alphaNN nn
        · rw [if_neg cover]
          exact w G gF (lt_of_not_ge small) cover oG)
  have sum : α+ε/2=1+8/Real.exp 1+ε := by dsimp [α,a]; ring
  simpa only [sum] using p

theorem rational_from_rounds [LinearOrder X] [PseudoMetricSpace X]
    (d : X → X → ℚ) (m : ∀ i j, (d i j:ℝ) = dist i j) (C F O : Finset X)
    (k c t : ℕ) (ε h : ℝ) (he : 0 < ε) (hh : 0 ≤ h) (h1 : h < 1)
    (tol : (((1+8/Real.exp 1)+h)*(1+h)^2+h^2)/(1-h) ≤ 1+8/Real.exp 1+ε/2)
    (ht : 0<t) (depth : 5184*(c:ℝ)*(1+(1+8/Real.exp 1+ε/2)+ε/2) ≤ (ε/2)*t)
    (P : Finset X → Plan X σ)
    (w : ∀ G ⊆ F, k < G.card → ¬(C ⊆ G ∧ C.card ≤ k) → RestrictionWitness (P G) d C G k c h)
    (oF : O ⊆ F) (no : O.Nonempty) (ko : O.card=k) :
    let S := rationalAlgorithm d C F k t c P
    S ⊆ F ∧ S.card=k ∧ S.Nonempty ∧ (rationalCost d C S:ℝ) ≤
      (1+8/Real.exp 1+ε)*(rationalCost d C O:ℝ) := by
  apply rational_from_selection d m C F O k c t ε he ht depth (fun G => (P G).selected d C G k c) _ oF no ko
  intro G sub big hard oG
  let W := w G sub big hard
  exact selected_from_means (P G) d C G O k c W.α W.μ W.rent W.initial W.frac W.floor
    (1+8/Real.exp 1) ε h W.δ W.bad no oG ko W.checked W.dual_nonneg W.floor_nonneg
    (by positivity) he hh h1 tol W.lp W.frac_nonneg W.grid W.floor_bound
    W.risk W.risk_budget W.start_ok W.escape W.terminal (fun j hj => (W.client j hj).bound W.floor_nonneg)

#print axioms rational_from_rounds
end KMeansHistory
