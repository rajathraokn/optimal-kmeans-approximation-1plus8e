import OrderedRound
import BudgetedSelection

namespace KMeansPhysicalCopies
open KMeansHistory
variable {F X : Type*} [LinearOrder F] [LinearOrder X]

/-- Selection on a supplied restriction. Its sampler uses rational graph and
action weights; the tracking potential does not occur in the computation. -/
def PreparedRun.orderedPlan (U : PreparedRun F X Δ) (d : X → X → ℚ)
    (geom : Geometry F) (S : Schedule Δ h) (b : ℚ) : Plan X (State F X Δ) where
  startState := U.initial
  step r state := orderedRound state geom (S.clock r) (fun u G => pivotThreshold b u.active G)
  rounds := S.rounds
  centers := fun u => (physicalCenters U.clients U.initial.old (U.radius d) U.fallback u).image U.site

theorem PreparedRun.orderedPlan_eq [PseudoMetricSpace X] (U : PreparedRun F X Δ) (d : X → X → ℚ)
    (metric : ∀ i j, (d i j:ℝ)=dist i j) (S : Schedule Δ h) (b : ℚ) :
    U.orderedPlan d (U.geometry d metric) S b = U.physicalPlan d metric S b := by
  unfold orderedPlan physicalPlan
  simp_rw [pivotThreshold_eq, orderedRound_eq]

end KMeansPhysicalCopies

namespace KMeansHistory
open KMeansPhysicalCopies
/-- The runtime input for grid preparation contains only the finite physical
initialization for each hard restriction. -/
abbrev MetricInput.RunBuilder (I : MetricInput) (E : FixedAccuracy ε) (L : Finset (Fin I.n) → Type*) :=
  ∀ G, HardRestriction I.clients I.facilities I.k G → PreparedRun (L G) (Fin I.n) (2^E.exponent)

def MetricInput.orderedChoice (I : MetricInput) (E : FixedAccuracy ε) (L : Finset (Fin I.n) → Type*)
    [∀ G, LinearOrder (L G)] (build : I.RunBuilder E L) (G : Finset (Fin I.n)) : Finset (Fin I.n) :=
  letI : Decidable (HardRestriction I.clients I.facilities I.k G) := by unfold HardRestriction; infer_instance
  if hg : HardRestriction I.clients I.facilities I.k G then
    let U := build G hg
    let geom : Geometry (L G) := ⟨fun i j => I.d (U.site i) (U.site j),
      fun i j => by
        have h := I.triangle (U.site i) (U.site j) (U.site i)
        rw [I.diagonal, I.symmetry (U.site j) (U.site i)] at h
        linarith, fun i => I.diagonal _⟩
    letI : DecidableEq (Fin I.n) := (inferInstance : LinearOrder (Fin I.n)).toDecidableEq
    (U.orderedPlan I.d geom E.schedule (E.schedule.threshold E.error)).selected
      I.d I.clients G I.k (E.schedule.allowance E.error)
  else ∅

def MetricInput.orderedMask (I : MetricInput) (E : FixedAccuracy ε) (L : Finset (Fin I.n) → Type*)
    [∀ G, LinearOrder (L G)] (build : I.RunBuilder E L) : List Bool :=
  mask (qExact I.d I.clients I.facilities (fun G => restrictedSelection I.clients G I.k (I.orderedChoice E L build))
    I.k E.depth (E.schedule.allowance E.error))

def MetricInput.initialRuns (I : MetricInput) (E : FixedAccuracy ε) (L : Finset (Fin I.n) → Type*)
    (builder : I.GridBuilder E L) : I.RunBuilder E L :=
  letI : MetricSpace (Fin I.n) := I.space
  fun G hg => (builder G hg).run

theorem MetricInput.orderedMask_eq (I : MetricInput) (E : FixedAccuracy ε) (L : Finset (Fin I.n) → Type*)
    [∀ G, LinearOrder (L G)] (builder : I.GridBuilder E L) :
    I.orderedMask E L (I.initialRuns E L builder) = I.preparedMask E L builder := by
  letI : MetricSpace (Fin I.n) := I.space
  have eq (G) : I.orderedChoice E L (I.initialRuns E L builder) G =
      gridChoice I.d (fun _ _ => rfl) I.clients I.facilities I.k L E.schedule E.error builder G := by
    unfold orderedChoice gridChoice initialRuns
    by_cases hg : HardRestriction I.clients I.facilities I.k G
    · simp only [dite_eq_left hg]
      letI : DecidableEq (Fin I.n) := (inferInstance : LinearOrder (Fin I.n)).toDecidableEq
      let U := (builder G hg).run
      let S := E.schedule
      let B := S.threshold E.error
      let c := S.allowance E.error
      change (U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S B).selected I.d I.clients G I.k c =
        (U.physicalPlan I.d (fun _ _ => rfl) S B).selected I.d I.clients G I.k c
      rw [U.orderedPlan_eq I.d (fun _ _ => rfl) S B]
    · simp only [dite_eq_right hg]
  unfold orderedMask preparedMask
  rw [funext eq]

/-- Exact budget and approximation for the executable selector, for any certified
grid builder. The builder and the global kernel bound are explicit inputs. -/
theorem MetricInput.ordered_output (I : MetricInput) (E : FixedAccuracy ε) (he : 0 < ε)
    (L : Finset (Fin I.n) → Type*) [∀ G, LinearOrder (L G)] [∀ G, Fintype (L G)]
    (builder : I.GridBuilder E L) (boxes : KMeansKernel.remaining) :
    let out := I.orderedMask E L (I.initialRuns E L builder)
    let S := readMask I.n out
    out.length = I.n ∧ S ⊆ I.facilities ∧ S.card = I.k ∧
      ∀ O ⊆ I.facilities, O.card = I.k → (rationalCost I.d I.clients S:ℝ) ≤
        (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ) := by
  rw [I.orderedMask_eq]
  exact I.prepared_output E he L builder boxes

/-- The mathematical specification on encoded inputs fixes one bounded family
of grids before seeing any comparator. Grid existence uses choice. -/
noncomputable def orderedBits (E : FixedAccuracy ε) : List Bool → List Bool :=
  runOnBits fun I => I.orderedMask E (fun G => Fin ((I.budgetedGrids E).count G))
    (I.initialRuns E _ (I.budgetedGrids E).build)

theorem orderedBits_eq (E : FixedAccuracy ε) : orderedBits E = budgetedSelection E := by
  exact congrArg runOnBits (funext (fun I : MetricInput =>
    I.orderedMask_eq E (fun G => Fin ((I.budgetedGrids E).count G)) (I.budgetedGrids E).build))

theorem orderedBits_bound (E : FixedAccuracy ε) (he : 0 < ε) (boxes : KMeansKernel.remaining)
    (I : MetricInput) :
    let out := orderedBits E I.encode
    let S := readMask I.n out
    out.length = I.n ∧ S ⊆ I.facilities ∧ S.card = I.k ∧
      ∀ O ⊆ I.facilities, O.card = I.k → (rationalCost I.d I.clients S:ℝ) ≤
        (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ) := by
  rw [orderedBits_eq]
  exact budgetedSelection_bound E he boxes I

#print axioms orderedBits_eq
#print axioms orderedBits_bound
#print axioms MetricInput.orderedMask_eq
#print axioms MetricInput.ordered_output
end KMeansHistory
