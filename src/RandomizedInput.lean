import RandomizedMeter
namespace KMeansHistory
open KMeansBudget KMeansPhysicalCopies KMeansLP
open scoped Classical
noncomputable section

/-- A fixed restriction uses exactly the same program for a bit tape and
for the finite law of independent fair bits. The common LP/grid family
is currently provided by budgetedGrids. -/
def MetricInput.restrictedWithBlocks {M : Type → Type v} [Monad M] (I : MetricInput)
    (draw : (σ : Type) → σ → Law σ → M σ) (A : RandomAccuracy ε) (fuel : ℕ)
    (G : Finset (Fin I.n)) : M (Option (Finset (Fin I.n))) :=
  letI : MetricSpace (Fin I.n) := I.space
  letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
  if hg : HardRestriction I.clients I.facilities I.k G then
    let D := (I.budgetedGrids A.plan).build G hg
    let U := D.run
    let S := A.plan.schedule
    let b := S.threshold A.plan.error
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S b
    let L := dualValue U.clients G I.k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ) D.lp.rent
    drawPlan (draw _ U.initial) P I.d U.clients G I.k (S.allowance A.plan.error) fuel A.threshold L
  else pure (some ∅)

def MetricInput.runWithBlocks {M : Type → Type v} [Monad M] (I : MetricInput)
    (draw : (σ : Type) → σ → Law σ → M σ) (A : RandomAccuracy ε) (K : ℕ) :=
  let m := (queryList I.d I.facilities A.depth).length
  drawExact (I.restrictedWithBlocks draw A (K*m)) I.d I.clients I.facilities I.k A.depth
    (A.plan.schedule.allowance A.plan.error)

theorem MetricInput.fair_program (I : MetricInput) (A : RandomAccuracy ε) (K : ℕ) :
    letI : MetricSpace (Fin I.n) := I.space
    let grids := I.budgetedGrids A.plan
    let m := (queryList I.d I.facilities A.depth).length
    @MetricInput.runWithBlocks _ Law lawMonad I (fun σ => @drawBlock σ Law lawMonad (fun _ => fairBit)) A K =
      exactLaw A I.d (fun _ _ => rfl) I.clients I.facilities I.k (fun G => Fin (grids.count G)) grids.build (K*m) := by
  letI : MetricSpace (Fin I.n) := I.space
  let grids := I.budgetedGrids A.plan
  let m := (queryList I.d I.facilities A.depth).length
  let funDraw := fun σ => @drawBlock σ Law lawMonad (fun _ => fairBit)
  have eq G : @MetricInput.restrictedWithBlocks _ Law lawMonad I funDraw A (K*m) G =
      sampleRestriction A I.d (fun _ _ => rfl) I.clients I.facilities I.k (fun G => Fin (grids.count G)) grids.build (K*m) G := by
    by_cases hg : HardRestriction I.clients I.facilities I.k G
    · rw [show funDraw = (fun σ => @blockLaw σ) from rfl]
      simp only [MetricInput.restrictedWithBlocks,dite_eq_left hg]
      have witness := sampleRestriction_is_drawPlan A I.d (fun _ _ => rfl) I.clients I.facilities I.k
        (fun H => Fin (grids.count H)) grids.build G hg (K*m)
      dsimp only at witness
      simpa only [grids] using witness
    · simp only [MetricInput.restrictedWithBlocks,sampleRestriction,dite_eq_right hg]
      rfl
  exact congrArg (fun draw => @drawExact Law lawMonad _ _ draw I.d I.clients I.facilities I.k
    A.depth (A.plan.schedule.allowance A.plan.error)) (funext eq)

theorem MetricInput.tape_blocks (I : MetricInput) (A : RandomAccuracy ε) (K : ℕ) (tape : ℕ → ℕ → Bool) :
    let m := (queryList I.d I.facilities A.depth).length
    usesAtMost (I.runWithBlocks (fun _ => meteredBlock tape) A K) (m*((K*m)*A.plan.schedule.rounds)) := by
  letI : MetricSpace (Fin I.n) := I.space
  intro m
  apply drawExact_blocks
  intro G _
  by_cases hg : HardRestriction I.clients I.facilities I.k G
  · simp only [MetricInput.restrictedWithBlocks,dite_eq_left hg]
    letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
    apply drawPlan_blocks
  · simp only [MetricInput.restrictedWithBlocks,dite_eq_right hg]
    intro c
    change c ≤ c+_
    omega

#print axioms MetricInput.fair_program
#print axioms MetricInput.tape_blocks
end
end KMeansHistory
