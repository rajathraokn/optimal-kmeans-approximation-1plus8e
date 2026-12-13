import OpenAIGridFinalB
import ComputedGridPlans
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansStageB KMeansGridPrecision KMeansLinkedGrid KMeansClipHandoff KMeansGridHandoff
local instance (priority := high) {n : ℕ} : DecidableEq (Label (Fin n)) :=
  (@KMeansGridInput.labelOrder (Fin n) _).toDecidableEq

def solverPlans (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :=
  constructPlans x.I.d x.I.clients x.F x.I.k Δ (MetricSolver.assignment x.I x.F x.eligible) h P

set_option maxHeartbeats 600000 in
theorem solverPlans_form (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    ∃ H need ceil, solverPlans x P = (trueCounts x P,planB x P H need ceil) := by
  let B := x.setup h P.M P.δ
  let E := coordinates B.facilities B.reps B.owner
  let y := fun p : Label (Site x) => heft p.2
  let rep := representative B.reps B.floorCost x.I.d P.M
  let a := trueCounts x P
  let tOf := fun s => if deficit B.unit B.owner y s = 0 then s else nearestOther B.reps x.I.d s
  let H := fun j => B.facilities.filter (fun i => B.owner i = some (rep j) ∨ B.owner i = some (tOf (rep j)))
  let kept := fun s => retained E (fun e => a.activation e s) (clipped Δ (incomingCount E a.activation s))
  let need := fun j (k : Supplier x) => if k = Sum.inl (rep j) then 1/(Δ:ℚ) *
      ((Δ - clipped Δ (incomingCount E a.activation (rep j)) : ℕ) : ℚ)
    else 1/(Δ:ℚ) * ∑ e ∈ E with claudeStarGroup (nearestOther B.reps x.I.d) e = k, (kept (rep j) e : ℚ)
  let ceil := fun j => Sum.elim (fun t => (unitRadius (B.bundle t) x.I.d j)^2)
    (fun i : Label (Site x) => (x.I.d j i.1)^2)
  refine ⟨H,need,ceil,?_⟩
  unfold solverPlans constructPlans
  rw [←MetricSolver.floorValue_exact]
  rfl

/-- The ordered piece counts for the two actual stages computed from the LP query. -/
theorem solver_output (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    let B := x.setup h P.M P.δ
    let a := solverPlans x P
    let E := coordinates B.facilities B.reps B.owner
    let q := handoff B.facilities B.owner (fun p => heft p.2) Δ (fun p => a.1.opening (.direct p))
      (incomingCount E a.1.activation)
    finalWord P x.query = enc (B.facilities.sort.map (outputCounts x.I.clients B.facilities Δ q
      (piecePrices x) a.2 (blocks B.facilities B.reps B.owner))) := by
  obtain ⟨H,need,ceil,eq⟩ := solverPlans_form x P
  rw [eq]
  exact finalWord_exact x P H need ceil

#print axioms solver_output
#print axioms finalWordMachine
end
end KMeansLP.GridEncoding
