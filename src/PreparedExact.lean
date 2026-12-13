import PreparedRestriction
import PhysicalSelection
import MetricInput

namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP
open scoped Classical
noncomputable section

/-- All input-dependent data are fixed before comparison with any optimal set. -/
structure RestrictedGrid (L X : Type*) [LinearOrder X] [PseudoMetricSpace X]
    (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ) (h : ℝ) where
  run : PreparedRun L X Δ
  clients : run.clients=C
  inside : ∀ i, run.site i ∈ G
  start : run.initial.active.card≤k*Δ+3
  lp : Assignment (fun (j:run.clients) (i:G) => d j i) k
  floor : ℝ
  floor_nonneg : 0≤floor
  floor_bound : run.clients.card*floor ≤ h*(dualValue run.clients G k
    (extendZero run.clients lp.α) (extendZero G lp.μ) lp.rent:ℝ)
  grid : ∑ j ∈ run.clients, run.initialCost j ≤
    (1+h)*∑ j ∈ run.clients, max (fraction d run.clients G k lp j:ℝ) floor

variable [LinearOrder X] [PseudoMetricSpace X]
variable (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (C F : Finset X) (k : ℕ)

def HardRestriction (G : Finset X) := G ⊆ F ∧ k<G.card ∧ ¬(C ⊆ G ∧ C.card≤k)

variable (L : Finset X → Type*) [∀ G, LinearOrder (L G)] [∀ G, Fintype (L G)]
variable (S : Schedule Δ h) (γ : ℚ)
variable (prepare : ∀ G, HardRestriction C F k G → RestrictedGrid (L G) X d C G k Δ h)

def gridChoice (G : Finset X) : Finset X :=
  if hg : HardRestriction C F k G then
    ((prepare G hg).run.physicalPlan d metric S (S.threshold γ)).selected d C G k (S.allowance γ)
  else ∅

theorem prepared_exact (ε : ℝ) (he : 0<ε) (hh : 0≤h) (h1 : h<1) (gp : 0<γ) (gh : (γ:ℝ)≤h)
    (tol : (((1+8/Real.exp 1)+h)*(1+h)^2+h^2)/(1-h) ≤ 1+8/Real.exp 1+ε/2)
    (t : ℕ) (ht : 0<t)
    (depth : 5184*((S.allowance γ):ℝ)*(1+(1+8/Real.exp 1+ε/2)+ε/2)≤(ε/2)*t)
    (boxes : KMeansKernel.remaining) (O : Finset X) (sub : O ⊆ F) (ne : O.Nonempty) (card : O.card=k) :
    let select := gridChoice d metric C F k L S γ prepare
    let centers := qExact d C F (fun G => restrictedSelection C G k select) k t (S.allowance γ)
    centers ⊆ F ∧ centers.card=k ∧ centers.Nonempty ∧
      (rationalCost d C centers:ℝ) ≤ (1+8/Real.exp 1+ε)*(rationalCost d C O:ℝ) := by
  apply rational_from_selection d metric C F O k (S.allowance γ) t ε he ht depth _ _ sub ne card
  intro G gF big hard oG
  have hg : HardRestriction C F k G := ⟨gF,big,hard⟩
  let D := prepare G hg
  let P := D.run.plan d metric S (S.threshold γ)
  have W : RestrictionWitness P d C G k (S.allowance γ) h := D.clients ▸
    D.run.restriction d metric G k D.lp S γ gp gh D.inside D.start D.floor D.floor_nonneg D.floor_bound D.grid boxes
  simp only [gridChoice,dite_eq_left hg]
  rw [D.run.selection_eq d metric S (S.threshold γ) C G k (S.allowance γ)]
  exact selected_from_means P d C G O k (S.allowance γ) W.α W.μ W.rent W.initial W.frac W.floor
    (1+8/Real.exp 1) ε h W.δ W.bad ne oG card W.checked W.dual_nonneg W.floor_nonneg
    (by positivity) he hh h1 tol W.lp W.frac_nonneg W.grid W.floor_bound
    W.risk W.risk_budget W.start_ok W.escape W.terminal (fun j hj => (W.client j hj).bound W.floor_nonneg)

#print axioms prepared_exact
end
end KMeansPhysicalCopies
