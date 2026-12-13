import OpenAIGridSignedRun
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

theorem normalized_exact {α : Type} [LinearOrder α] {n} (E : Finset α)
    (J : RawObjective α (Fin n)) (s q : Point α) (ok : supported E J) :
    let β := weight s
    let u := width β q
    let x := KMeansStageA.start β q
    let c := J.offset q
    let l := J.slopes β
    let ts := J.terms β q
    roundStage (E.sort.map (fun i => (q i,s i,u i,x i)),planCode E c l ts) =
      E.sort.map (normalizedPlan E s q (markedBase c l) (ts.map Marked.item)) := by
  dsimp only
  exact roundStage_exact E s _ _ _ _ (fun y => score_raw E J (weight s) q _ y ok) q

def normalizedWord {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (w : List Bool) :=
  enc (roundStage (stageInputs P (geometryOf P.M (WordReader.read (α:=Raw) (gridInput h w)))))

def normalizedWordMachine {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    OAI.MetricKMedianRecovery.BitMachine.PolyComputes (normalizedWord P) :=
  prepareWordProgram h (fun r : Raw => roundStage (stageInputs P (geometryOf P.M r)))
    ((Poly.comp roundStage_poly (Poly.comp (stageInputs_poly P) (geometryOf_poly P.M))).program)

theorem normalizedWord_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    let B := x.setup h P.M P.δ
    let E := coordinates B.facilities B.reps B.owner
    let q := fun i => (Δ:ℚ)*wt B.unit B.owner (fun p => heft p.2) P.γ i
    let s := signed B.reps B.unit B.owner
    let β := weight s
    let J := actualRaw x h P.M P.δ P.γ P.T (1/(Δ:ℚ)) P.ν
    normalizedWord P x.query = enc (E.sort.map (normalizedPlan E s q
      (markedBase (J.offset q) (J.slopes β)) ((J.terms β q).map Marked.item))) := by
  have eq : x.query = x.word := (word_queryCode x).symm
  dsimp only
  rw [normalizedWord,eq,gridInput_exact,WordReader.read_enc,geometryOf_exact,stageInputs_exact]
  apply congrArg enc
  exact normalized_exact _ _ _ _ (actual_supported x h P.M P.δ P.γ P.T _ P.ν)

#print axioms normalizedWordMachine
#print axioms normalizedWord_exact
end
end KMeansLP.GridEncoding
