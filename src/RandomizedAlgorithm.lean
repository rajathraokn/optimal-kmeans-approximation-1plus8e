import RandomizedCalls
import OpenRandomTimeoutThird
namespace KMeansHistory
open KMeansBudget
open scoped BigOperators

/-- Executable sampling interface for a prepared restriction. Each retry
requests one sampled path through the conditional round laws. -/
def drawPlan {M : Type u → Type v} [Monad M] {σ X : Type u} [DecidableEq X] (draw : Law σ → M σ)
    (P : Plan X σ) (d : X → X → ℚ) (C G : Finset X) (k c fuel : ℕ) (β L : ℚ) : M (Option (Finset X)) := do
  let o ← retryWith (fun _ => samplePath draw P.startState P.step P.rounds)
    (trialPass P d C G k c β L) fuel
  pure (o.map P.centers)

def finishTable [LinearOrder X] (d : X → X → ℚ) (C F : Finset X) (k t c : ℕ)
    (answers : List (Finset X × Finset X)) :=
  qExact d C F (fun G => restrictedSelection C G k (fun z => (tableAnswer z answers).getD ∅)) k t c

def drawExact {M : Type u → Type v} [Monad M] {X : Type u} [LinearOrder X]
    (draw : Finset X → M (Option (Finset X))) (d : X → X → ℚ) (C F : Finset X) (k t c : ℕ) :
    M (Option (Finset X)) := do
  let answers ← collectAnswers draw (queryList d F t)
  pure (answers.map (finishTable d C F k t c))

theorem exists_supported_some (l : Law (Option X)) (pos : eventMass l Option.isNone < 1) :
    ∃ w x, (w,some x) ∈ l.atoms := by
  by_contra! h
  have cmp : 1 ≤ eventMass l Option.isNone := by
    conv_lhs => rw [←exp_const l 1]
    apply exp_mono
    intro e he
    cases v : e.2 with
    | none => simp
    | some x => exact False.elim (h e.1 x (by simpa only [←v] using he))
  linarith

end KMeansHistory
namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP KMeansBudget
open scoped Classical
noncomputable section
variable {ε : ℝ} [LinearOrder X] [MetricSpace X]
variable (A : RandomAccuracy ε) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (C F : Finset X) (k : ℕ) (labels : Finset X → Type*) [∀ G,LinearOrder (labels G)] [∀ G,Fintype (labels G)]
variable (build : ∀ G, HardRestriction C F k G →
  RestrictedGrid (labels G) X d C G k (2^A.plan.exponent) A.plan.error)


end
end KMeansPhysicalCopies
