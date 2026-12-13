import OpenAIGridClientB
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansStageB KMeansGridPrecision KMeansLinkedGrid KMeansClipHandoff
local instance (priority := high) {n : ℕ} : DecidableEq (Label (Fin n)) :=
  (@KMeansGridInput.labelOrder (Fin n) _).toDecidableEq

def costPlanB {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (z : GeometryData) :=
  batchPlan ((List.range z.2.length).map (clientB P z))

def finalB {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (z : GeometryData) :=
  closeB (bundleBlocks P.δ z,transfer P z,costPlanB P z)

@[fun_prop] theorem costPlanB_poly {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) : Poly (costPlanB P) := by
  unfold costPlanB
  apply Poly.comp batchPlan_poly
  apply Poly.list_map
  · exact clientB_poly P
  · exact Poly.comp Poly.list_indices (g:=fun v : GeometryData => v.2) (by fun_prop)

set_option maxHeartbeats 600000 in
theorem finalB_poly {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) : Poly (finalB P) := by
  have machine := Poly.comp closeB_poly (Poly.pair (bundleBlocks_poly P.δ)
    (Poly.pair (transfer_poly P) (costPlanB_poly P)))
  exact machine

theorem costPlanB_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h)
    (H : Site x → Finset (Label (Site x))) (need ceil : Site x → Supplier x → ℚ) :
    let B := x.setup h P.M P.δ
    costPlanB P (encodedGeometry x h P.M) = modelCode B.facilities
      (stageModel x.I.clients B.facilities Δ (trueTransfer x P) (piecePrices x) (planB x P H need ceil)) := by
  let B := x.setup h P.M P.δ
  let m := fun j => model B.facilities (1/(Δ:ℚ)) (trueTransfer x P) (piecePrices x j) (planB x P H need ceil j)
  rw [costPlanB,mapClients x h P.M _ (fun j => modelCode B.facilities (m j))
    (clientB_exact x P H need ceil)]
  exact batchPlan_exact B.facilities m (x.I.clients.sort (· ≤ ·))

theorem finalB_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h)
    (H : Site x → Finset (Label (Site x))) (need ceil : Site x → Supplier x → ℚ) :
    let B := x.setup h P.M P.δ
    finalB P (encodedGeometry x h P.M) = B.facilities.sort.map (outputCounts x.I.clients
      B.facilities Δ (trueTransfer x P) (piecePrices x) (planB x P H need ceil)
      (blocks B.facilities B.reps B.owner)) := by
  let B := x.setup h P.M P.δ
  have sub : ∀ S ∈ blocks B.facilities B.reps B.owner,S ⊆ B.facilities := by
    intro S hS
    rcases (block_mem _ _ _ _).mp hS with ⟨s,_,rfl⟩|⟨p,hp,rfl⟩
    · exact Finset.filter_subset _ _
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hp).1
  dsimp only
  rw [finalB,bundleBlocks_exact x h P.M P.δ P.delta.1.le,transfer_exact,costPlanB_exact x P H need ceil]
  exact closeB_stage x.I.clients B.facilities Δ (trueTransfer x P) (piecePrices x) (planB x P H need ceil)
    (blocks B.facilities B.reps B.owner) sub

def finalWord {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) (w : List Bool) :=
  enc (finalB P (geometryOf P.M (WordReader.read (α:=Raw) (gridInput h w))))
def finalWordMachine {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    OAI.MetricKMedianRecovery.BitMachine.PolyComputes (finalWord P) :=
  prepareWordProgram h (fun r : Raw => finalB P (geometryOf P.M r))
    ((Poly.comp (finalB_poly P) (geometryOf_poly P.M)).program)

theorem finalWord_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h)
    (H : Site x → Finset (Label (Site x))) (need ceil : Site x → Supplier x → ℚ) :
    let B := x.setup h P.M P.δ
    finalWord P x.query = enc (B.facilities.sort.map (outputCounts x.I.clients
      B.facilities Δ (trueTransfer x P) (piecePrices x) (planB x P H need ceil)
      (blocks B.facilities B.reps B.owner))) := by
  have eq : x.query = x.word := (word_queryCode x).symm
  dsimp only
  rw [finalWord,eq,gridInput_exact,WordReader.read_enc,geometryOf_exact,finalB_exact x P H need ceil]

#print axioms finalWordMachine
#print axioms finalWord_exact
end
end KMeansLP.GridEncoding
