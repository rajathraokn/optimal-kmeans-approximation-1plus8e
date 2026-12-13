import OpenAIGridClientData
import OpenAIGridSortedClients
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

def completeRaw (M δ γ T g ν : ℚ) (z : GeometryData) :=
  let co := normalization δ γ z
  addRaw (scaleRaw co.1 (sumRaw ((List.range z.2.length).map (clientData M δ γ T g ν z))))
    (scaleRaw co.2 (penaltyCode δ γ g z))

@[fun_prop] theorem completeRaw_poly (M δ γ T g ν : ℚ) : Poly (completeRaw M δ γ T g ν) := by
  have clients : Poly (fun z : GeometryData => (List.range z.2.length).map (clientData M δ γ T g ν z)) := by
    apply Poly.list_map
    · exact clientData_poly M δ γ T g ν
    · exact Poly.comp Poly.list_indices (g:=fun v : GeometryData => v.2) (by fun_prop)
  have co := normalization_poly δ γ
  have machine := Poly.comp addRaw_poly (Poly.pair
    (Poly.comp scaleRaw_poly (Poly.pair (Poly.comp Poly.fst co) (Poly.comp sumRaw_poly clients)))
    (Poly.comp scaleRaw_poly (Poly.pair (Poly.comp Poly.snd co) (penaltyCode_poly δ γ g))))
  exact machine

def actualRaw (x : Instance) (h M δ γ T g ν : ℚ) :=
  let B := x.setup h M δ
  let y := fun p : Label (Fin x.I.n) => heft p.2
  let C0 := ∑ s ∈ B.reps, deficit B.unit B.owner y s
  claudeAdd (claudeScale (1/∑ j ∈ x.I.clients, B.floorCost j)
    (claudeSum x.I.clients.sort (actualClient x h M δ T g ν)))
    (claudeScale (if C0 = 0 then 0 else 4/(γ*C0)) (penaltyObjective B.facilities B.reps B.unit B.owner y γ g))

theorem completeRaw_exact (x : Instance) (h M δ γ T g ν : ℚ) (hδ : 0 ≤ δ) :
    let B := x.setup h M δ
    completeRaw M δ γ T g ν (encodedGeometry x h M) =
      rawCode (coordinates B.facilities B.reps B.owner) (actualRaw x h M δ γ T g ν) := by
  let B := x.setup h M δ
  let E := coordinates B.facilities B.reps B.owner
  dsimp only
  unfold completeRaw
  rw [mapClients x h M _ (fun j => rawCode E (actualClient x h M δ T g ν j))
    (clientData_exact x h M δ γ T g ν hδ),normalization_exact x h M δ γ hδ,
    penaltyCode_exact x h M δ γ g hδ]
  dsimp only
  rw [sumRaw_exact E (x.I.clients.sort (· ≤ ·)) (actualClient x h M δ T g ν),
    scaleRaw_exact,scaleRaw_exact,addRaw_exact]
  rfl

def completeWord (h M δ γ T g ν : ℚ) (w : List Bool) :=
  enc (completeRaw M δ γ T g ν (geometryOf M (WordReader.read (α:=Raw) (gridInput h w))))
def completeWordMachine (h M δ γ T g ν : ℚ) :
    OAI.MetricKMedianRecovery.BitMachine.PolyComputes (completeWord h M δ γ T g ν) :=
  prepareWordProgram h (fun r : Raw => completeRaw M δ γ T g ν (geometryOf M r))
    ((Poly.comp (completeRaw_poly M δ γ T g ν) (geometryOf_poly M)).program)

theorem completeWord_exact (x : Instance) (h M δ γ T g ν : ℚ) (hδ : 0 ≤ δ) :
    let B := x.setup h M δ
    completeWord h M δ γ T g ν x.query =
      enc (rawCode (coordinates B.facilities B.reps B.owner) (actualRaw x h M δ γ T g ν)) := by
  have eq : x.query = x.word := (word_queryCode x).symm
  dsimp only
  rw [completeWord,eq,gridInput_exact,WordReader.read_enc,geometryOf_exact,
    completeRaw_exact x h M δ γ T g ν hδ]

#print axioms completeWordMachine
#print axioms completeWord_exact
end
end KMeansLP.GridEncoding
