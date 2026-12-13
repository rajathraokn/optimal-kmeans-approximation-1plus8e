import ReachedRounds
import DualBound
import PreparedLeaves

namespace KMeansHistory
open KMeansBudget

structure Plan (X σ : Type*) where
  startState : σ
  step : ℕ → σ → Law σ
  rounds : ℕ
  centers : σ → Finset X

def Plan.finalLaw (P : Plan X σ) : Law σ := run P.startState P.step P.rounds

def Plan.eligible [DecidableEq X] (P : Plan X σ) (G : Finset X) (k c : ℕ) (u : σ) : Bool :=
  decide ((P.centers u).Nonempty ∧ P.centers u ⊆ G ∧ (P.centers u).card ≤ k+c)

def Plan.selected [DecidableEq X] (P : Plan X σ) (d : X → X → ℚ) (C G : Finset X) (k c : ℕ) :
    Finset X :=
  match pick P.finalLaw (P.eligible G k c) (fun u => rationalCost d C (P.centers u)) with
  | none => ∅
  | some u => P.centers u

def clientCost [DecidableEq X] (d : X → X → ℚ) (j : X) (S : Finset X) : ℚ :=
  if h : S.Nonempty then ((S.image (d j)).min' (h.image _))^2 else 0

theorem cost_sum [DecidableEq X] (d : X → X → ℚ) (C S : Finset X) :
    (rationalCost d C S : ℝ) = ∑ j ∈ C, (clientCost d j S : ℝ) := by
  by_cases h : S.Nonempty <;> simp [rationalCost,clientCost,h]

private theorem mean_pass (l : Law σ) (ok bad : σ → Bool)
    (terminal : ∀ a ∈ l.atoms, bad a.2 = false → ok a.2 = true) :
    1 ≤ expect l (fun s => if ok s then 1 else 0)+expect l (fun s => if bad s then 1 else 0) := by
  rw [← exp_add]
  calc
    (1:ℝ) = expect l (fun _ => 1) := (exp_const _ _).symm
    _ ≤ _ := by
      apply exp_mono
      intro a ha
      cases h : bad a.2 with
      | false => simp [terminal a ha h,h]
      | true => cases ok a.2 <;> norm_num

/-- After checking the dual data, aggregate actual costs on the reached
law and select its least-cost eligible rational leaf. A positive output
probability is unnecessary in the selection code. -/
theorem selected_from_means [DecidableEq X] (P : Plan X σ) (d : X → X → ℚ)
    (C G O : Finset X) (k c : ℕ) (α μ : X → ℚ) (rent : ℚ)
    (initial frac : X → ℝ) (floor a ε h δ : ℝ) (bad : ℕ → σ → Bool)
    (hO : O.Nonempty) (oG : O ⊆ G) (ko : O.card = k)
    (checked : dualCheck d C G α μ rent = true) (hL : 0 ≤ dualValue C G k α μ rent)
    (hf : 0 ≤ floor) (ha : 0 ≤ a) (he : 0 < ε) (hh : 0 ≤ h) (h1 : h < 1)
    (tolerance : ((a+h)*(1+h)^2+h^2)/(1-h) ≤ a+ε/2)
    (lp : ∑ j ∈ C, frac j ≤ (dualValue C G k α μ rent:ℝ))
    (fracNN : ∀ j ∈ C, 0 ≤ frac j)
    (grid : ∑ j ∈ C, initial j ≤ (1+h)*∑ j ∈ C, max (frac j) floor)
    (floorBound : C.card*floor ≤ h*(dualValue C G k α μ rent:ℝ))
    (risk : 0 ≤ δ) (riskBudget : (P.rounds:ℝ)*δ ≤ h)
    (startOK : bad 0 P.startState = false)
    (escape : ∀ r < P.rounds, ∀ b ∈ (run P.startState P.step r).atoms, bad r b.2 = false →
      expect (P.step r b.2) (fun s => if bad (r+1) s then 1 else 0) ≤ δ)
    (terminal : ∀ b ∈ P.finalLaw.atoms, bad P.rounds b.2 = false → P.eligible G k c b.2 = true)
    (clients : ∀ j ∈ C, expect P.finalLaw (fun u => (clientCost d j (P.centers u):ℝ)) ≤
      (a+h)*initial j+h*floor) :
    let S := P.selected d C G k c
    S.Nonempty ∧ S ⊆ G ∧ S.card ≤ k+c ∧
      (rationalCost d C S : ℝ) ≤ (a+ε/2)*(rationalCost d C O : ℝ) := by
  let L : ℝ := dualValue C G k α μ rent
  let law := P.finalLaw
  let good := P.eligible G k c
  let price := fun u => rationalCost d C (P.centers u)
  have tail := count_tail P.startState P.step bad δ risk startOK P.rounds escape
  have coverage := mean_pass law good (bad P.rounds) terminal
  have weight : 1-h ≤ expect law (fun s => if good s then 1 else 0) := by
    change expect law _ ≤ _ at tail
    linarith only [tail,coverage,riskBudget]
  obtain ⟨u,chosen,member,low⟩ := selected_cost law good price (lt_of_lt_of_le (by linarith) weight)
    (fun z _ => rationalCost_nonneg d C (P.centers z.2))
  have ok : good u = true := (List.mem_filter.mp member).2
  obtain ⟨nonempty,sub,size⟩ := of_decide_eq_true ok
  have selected : P.selected d C G k c = P.centers u := by
    change (match pick law good price with | none => ∅ | some v => P.centers v) = _
    rw [chosen]
  dsimp only
  rw [selected]
  refine ⟨nonempty,sub,size,?_⟩
  have total := KMeansAccuracy.prepared_total C initial frac L floor h fracNN hh hf lp floorBound grid
  have agg := Finset.sum_le_sum clients
  simp only [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at agg
  have sum : expect law (fun u => (price u:ℝ)) =
      ∑ j ∈ C, expect law (fun u => (clientCost d j (P.centers u):ℝ)) := by
    dsimp only [price]
    simp_rw [cost_sum]
    exact exp_sum _ _ _
  rw [sum] at low
  have wp := mul_le_mul_of_nonneg_left weight
    (show (0:ℝ) ≤ price u by exact_mod_cast rationalCost_nonneg d C (P.centers u))
  have hmean : (price u:ℝ)*(1-h) ≤ ((a+h)*(1+h)^2+h^2)*L := by
    nlinarith only [wp,low,agg,mul_le_mul_of_nonneg_left total (show 0 ≤ a+h by positivity),
      mul_le_mul_of_nonneg_left floorBound hh]
  have hb := (div_le_iff₀ (sub_pos.mpr h1)).mp tolerance
  have lower : L ≤ (rationalCost d C O:ℝ) := by
    dsimp only [L]
    exact_mod_cast dual_correct d C G O k α μ rent checked oG ko.le hO
  have scaled := mul_le_mul_of_nonneg_right hb (show 0 ≤ L by dsimp only [L]; exact_mod_cast hL)
  have rel : (price u:ℝ) ≤ (a+ε/2)*L := by
    apply (le_of_mul_le_mul_right ?_ (sub_pos.mpr h1))
    linarith only [hmean,scaled]
  exact rel.trans (mul_le_mul_of_nonneg_left lower (by positivity))

end KMeansHistory
