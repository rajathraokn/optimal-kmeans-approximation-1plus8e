import OpenAIGridTableExact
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

def stageCounts {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (z : GeometryData) :=
  emitRows (snapshot (groupTable P.δ P.γ z) (stageInputs P z))

@[fun_prop] theorem stageCounts_poly {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) : Poly (stageCounts P) := by
  have machine := Poly.comp emitRows_poly (Poly.comp snapshot_poly
    (Poly.pair (groupTable_poly P.δ P.γ) (stageInputs_poly P)))
  exact machine

def countWord {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (w : List Bool) :=
  enc (stageCounts P (geometryOf P.M (WordReader.read (α:=Raw) (gridInput h w))))

def countWordMachine {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    OAI.MetricKMedianRecovery.BitMachine.PolyComputes (countWord P) :=
  prepareWordProgram h (fun r : Raw => stageCounts P (geometryOf P.M r))
    ((Poly.comp (stageCounts_poly P) (geometryOf_poly P.M)).program)

def trueCounts (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :=
  let B := x.setup h P.M P.δ
  let y := fun p : Label (Fin x.I.n) => heft p.2
  let r := representative B.reps B.floorCost x.I.d P.M
  let near := fun j => ¬ (P.T^2*B.floorCost j < (farScale B x.I.d y (r j))^2)
  stageATable B x.I.d x.I.clients Δ P near r

set_option maxHeartbeats 600000 in
theorem stageCounts_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    let B := x.setup h P.M P.δ
    let E := coordinates B.facilities B.reps B.owner
    stageCounts P (encodedGeometry x h P.M) =
      tableCode E (canonicalTargets B.reps B.unit B.owner) (trueCounts x P) := by
  let B := x.setup h P.M P.δ
  let q := fun i => (Δ:ℚ)*wt B.unit B.owner (fun p => heft p.2) P.γ i
  let J := actualRaw x h P.M P.δ P.γ P.T (1/(Δ:ℚ)) P.ν
  dsimp only
  rw [stageCounts,groupTable_exact x h P.M P.δ P.γ P.delta.1.le,stageInputs_exact]
  exact emit_settled B.facilities B.reps B.unit B.owner q J
    (actual_supported x h P.M P.δ P.γ P.T _ P.ν)

/-- Full Stage A machine on a restricted metric. The row at each coordinate carries
    its opening, nominal count and the labelled activation counts at all its targets. -/
theorem countWord_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    let B := x.setup h P.M P.δ
    let E := coordinates B.facilities B.reps B.owner
    countWord P x.query = enc (tableCode E (canonicalTargets B.reps B.unit B.owner) (trueCounts x P)) := by
  have eq : x.query = x.word := (word_queryCode x).symm
  dsimp only
  rw [countWord,eq,gridInput_exact,WordReader.read_enc,geometryOf_exact,stageCounts_exact]

#print axioms countWordMachine
#print axioms countWord_exact
end
end KMeansLP.GridEncoding
