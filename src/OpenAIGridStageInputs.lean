import OpenAIGridRawSupports
import ExplicitStageATable
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective KMeansGridPrecision

def stageInputs {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (z : GeometryData) :=
  let rows := pointRows Δ (starTables P.δ P.γ z)
  (rows,normalizeRaw (scales rows) (completeRaw P.M P.δ P.γ P.T (1/(Δ:ℚ)) P.ν z))

@[fun_prop] theorem stageInputs_poly {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) : Poly (stageInputs P) := by
  have rows := Poly.comp (pointRows_poly Δ) (starsPolynomial P.δ P.γ)
  have raw := completeRaw_poly P.M P.δ P.γ P.T (1/(Δ:ℚ)) P.ν
  have machine := Poly.pair rows (Poly.comp normalizeRaw_poly (Poly.pair (Poly.comp scales_poly rows) raw))
  exact machine

def stageWord {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (w : List Bool) :=
  enc (stageInputs P (geometryOf P.M (WordReader.read (α:=Raw) (gridInput h w))))
def stageWordMachine {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    OAI.MetricKMedianRecovery.BitMachine.PolyComputes (stageWord P) :=
  prepareWordProgram h (fun r : Raw => stageInputs P (geometryOf P.M r))
    ((Poly.comp (stageInputs_poly P) (geometryOf_poly P.M)).program)

theorem stageInputs_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    let B := x.setup h P.M P.δ
    let E := coordinates B.facilities B.reps B.owner
    let m := wt B.unit B.owner (fun p => heft p.2) P.γ
    let u := signed B.reps B.unit B.owner
    let q := fun i => (Δ:ℚ)*m i
    let J := actualRaw x h P.M P.δ P.γ P.T (1/(Δ:ℚ)) P.ν
    stageInputs P (encodedGeometry x h P.M) = (E.sort.map (truePoint Δ m u),
      planCode E (J.offset q) (J.slopes (weight u)) (J.terms (weight u) q)) := by
  dsimp only [stageInputs]
  rw [pointRows_exact x h P.M P.δ P.γ P.delta.1.le Δ, initial_scales,
    completeRaw_exact x h P.M P.δ P.γ P.T _ P.ν P.delta.1.le]
  exact congrArg (Prod.mk _) (normalize_exact _ _ _ _ (actual_supported x h P.M P.δ P.γ P.T _ P.ν))

/- The word machine produces the very data consumed by the count-table routine in constructPlans. -/
set_option maxHeartbeats 600000 in
theorem stageWord_spec (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    let B := x.setup h P.M P.δ
    let E := coordinates B.facilities B.reps B.owner
    let y := fun p : Label (Fin x.I.n) => heft p.2
    let m := wt B.unit B.owner y P.γ
    let u := signed B.reps B.unit B.owner
    let q := fun i => (Δ:ℚ)*m i
    let r := representative B.reps B.floorCost x.I.d P.M
    let near := fun j => ¬ (P.T^2*B.floorCost j < (farScale B x.I.d y (r j))^2)
    let J := actualRaw x h P.M P.δ P.γ P.T (1/(Δ:ℚ)) P.ν
    let c := J.offset q
    let lin := J.slopes (weight u)
    let ts := J.terms (weight u) q
    stageWord P x.query = enc (E.sort.map (truePoint Δ m u),planCode E c lin ts) ∧
      stageATable B x.I.d x.I.clients Δ P near r =
        settledTable E B.reps B.unit B.owner q c lin ts := by
  have eq : x.query = x.word := (word_queryCode x).symm
  dsimp only
  constructor
  · rw [stageWord,eq,gridInput_exact,WordReader.read_enc,geometryOf_exact,stageInputs_exact]
  · rfl

#print axioms stageWordMachine
#print axioms stageWord_spec
end
end KMeansLP.GridEncoding
