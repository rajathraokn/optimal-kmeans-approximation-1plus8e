import OpenAIGridUsedWord
import ClaudeCentersPassBridge
import OpenAIHardTrialRuntime
import OpenAIGridStartRows
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansRuntime KMeansRuntime.Hard KMeansRuntime.StateWord KMeansRuntime.Centers KMeansBudget
open KMeansPhysicalCopies.GeneratedHistory KMeansPhysicalCopies.MachineInterop KMeansPhysicalCopies.GraphFromState
open KMeansLP.FieldMachines KMeansLP.MetricSolver KMeansLP.QueryBridge KMeansBoxQuery
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations

def allSites (w : List Bool) := List.replicate (clientMaskOf w).length true

def allSitesMachine : PolyComputes allSites := by
  have m := UnaryResources.copy_computes clientMaskOf_computes (const_computes [true])
  convert m using 1
  funext e
  change _ = RepeatedAppend.copies _ (List.replicate 1 true)
  rw [UnaryResources.copies_replicate,Nat.mul_one]
  rfl

theorem allSites_eq (x : Instance) : allSites x.word = QueryInput.mask (Finset.univ : Finset (Fin x.I.n)) := by
  have e : clientMaskOf x.word = QueryInput.mask x.I.clients := clientMaskOf_restricted (tableOf x.I) x.F
  rw [allSites,e,QueryInput.mask_length]
  apply List.ext_getElem <;> simp [QueryInput.mask]

def distList (w : List Bool) :=
  let ids := maskIndices (allSites w)
  distanceTable (FieldMachines.ctxOf w) ids ids

def distListMachine : PolyComputes distList :=
  distanceProgram ctxOf_computes (maskIndices_computes allSitesMachine) (maskIndices_computes allSitesMachine)

theorem allAsc {n : ℕ} (f : Fin n → β) :
    (QueryInput.ascending (Finset.univ : Finset (Fin n))).map (fun i => f i.1) = List.ofFn f := by
  have h : (QueryInput.ascending (Finset.univ : Finset (Fin n))).map Subtype.val =
      List.ofFn (fun j : Fin n => j) := by
    apply List.SortedLT.eq_of_mem_iff
    · rw [List.sortedLT_iff_pairwise,List.pairwise_map]
      exact (Finset.univ : Finset (Fin n)).attach.sortedLT_sort.pairwise
    · exact List.sortedLT_ofFn_iff.mpr strictMono_id
    · intro a
      simp only [QueryInput.ascending,List.mem_map,Finset.mem_sort,Finset.mem_attach,List.mem_ofFn]
      exact ⟨fun _ => ⟨a,rfl⟩,fun _ => ⟨⟨a,Finset.mem_univ _⟩,trivial,rfl⟩⟩
  have e := congrArg (List.map f) h
  rw [List.map_map,List.map_ofFn] at e
  exact e

theorem distList_eq (x : Instance) :
    distList x.word = WordList.encode ((distRows x.I.d).map RationalArray.encode) := by
  let U : Finset (Fin x.I.n) := Finset.univ
  have ctx : CtxOK (FieldMachines.ctxOf x.word) x.I.n x.I.d x.I.k ((tableOf x.I).commonDen^2) := by
    have hc := ctxOf_restricted (tableOf x.I) (tableOf_square x.I) x.F
    rw [distance_tableOf] at hc
    exact hc
  have eq : submatrix x.I.d U U = distRows x.I.d := by
    unfold submatrix U distRows
    erw [allAsc (fun j => (QueryInput.ascending (Finset.univ : Finset (Fin x.I.n))).map (fun i => x.I.d j i.val))]
    apply congrArg List.ofFn
    funext j
    exact allAsc (x.I.d j)
  dsimp only [distList]
  rw [allSites_eq,distanceTable_exact ctx U U,eq]

def distWord (w : List Bool) := convertList (convertList ratio) (distList w)
def distWordMachine : PolyComputes distWord :=
  distListMachine.comp (convertListMachine (convertListMachine ratioMachine))

theorem distWord_eq (x : Instance) : distWord x.query = enc (distRows x.I.d) := by
  have row (xs : List ℚ) :
      convertList ratio (RationalArray.encode xs) = Binary.encodeList Binary.Ratio.encode xs :=
    convertList_exact ratio ratio_exact xs
  rw [distWord,Instance.query,←word_queryCode x,distList_eq]
  exact convertList_exact (convertList ratio) row _

#print axioms distWordMachine
#print axioms distWord_eq

end
end KMeansLP.GridEncoding

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansRuntime KMeansRuntime.Hard KMeansRuntime.StateWord KMeansRuntime.Centers KMeansBudget
open KMeansPhysicalCopies.GeneratedHistory KMeansPhysicalCopies.MachineInterop KMeansPhysicalCopies.GraphFromState
open KMeansLP.FieldMachines KMeansLP.MetricSolver KMeansLP.QueryBridge KMeansBoxQuery
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations

local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansStageB KMeansGridPrecision KMeansLinkedGrid KMeansClipHandoff KMeansGridHandoff
local instance (priority := high) {n : ℕ} : DecidableEq (Label (Fin n)) :=
  (@KMeansGridInput.labelOrder (Fin n) _).toDecidableEq


def pointIds (v : Raw) := (pieceList v).map fun p => v.1.1.2[p.1]?.getD 0
@[fun_prop] theorem pointIds_poly : Poly pointIds := by
  unfold pointIds; apply Poly.list_map <;> fun_prop

theorem pointIds_eq (x : Instance) (h M δ : ℚ) :
    pointIds (x.view h) = (x.setup h M δ).facilities.sort.map (fun p => p.1.val) := by
  rw [pointIds,←pack_ord,←ordered_labels x h M δ,List.map_map,List.map_map]
  apply List.map_congr_left
  intro p _
  change (siteIds x.F)[p.1.val]?.getD 0 = _
  rw [siteIds,map_enum]
  simp only [List.getElem?_ofFn,dite_eq_left p.1.isLt,Option.getD_some]
  rfl

def siteWord (h : ℚ) (w : List Bool) :=
  enc (pointIds (WordReader.read (α:=Raw) (gridInput h w)))

def siteWordMachine (h : ℚ) : PolyComputes (siteWord h) :=
  prepareWordProgram h pointIds pointIds_poly.program

theorem siteWord_eq {ε : ℝ} (A : FixedAccuracy ε) (I : MetricInput)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G) :
    let data := solverStageInputs I A G hg
    let B := explicitStars A I.d I.clients G I.k data.W
    siteWord A.error (queryCode I G) = enc (B.facilities.sort.map (fun p => p.1.val)) := by
  let x : Instance := ⟨I,G,Finset.card_pos.mp (lt_trans I.positive (hardRestriction_big hg))⟩
  have eq : queryCode I G = x.word := (word_queryCode x).symm
  dsimp only [solverStageInputs,explicitStars]
  rw [siteWord,eq,gridInput_exact,WordReader.read_enc,pointIds_eq x A.error A.grid.M A.grid.δ,
    ←MetricSolver.floorValue_exact]
  rfl

abbrev Distances := List (List ℚ)
def allPrices (v : List ℕ × Distances) :=
  v.2.map fun row => v.1.map fun i => (row[i]?.getD 0)*(row[i]?.getD 0)
@[fun_prop] theorem allPrices_poly : Poly allPrices := by
  unfold allPrices; apply Poly.list_map
  · apply Poly.list_map <;> fun_prop
  · fun_prop

theorem allPrices_eq {α : Type} {n} (l : List α) (site : α → Fin n) (d : Fin n → Fin n → ℚ) :
    allPrices (l.map (fun i => (site i).val),distRows d) =
      List.ofFn fun j => l.map (fun i => (d j (site i))^2) := by
  simp only [allPrices,distRows,List.map_ofFn,List.map_map,Function.comp_def,pow_two]
  simp

theorem pair_enc {α β} [Coding α] [Coding β] (a : α) (b : β) :
    pairBits (enc a,enc b) = enc (a,b) := by rw [pair_eq]; rfl

def readThen {α β} [Coding α] [Coding β] [WordReader α] (f : α → β) (w : List Bool) :=
  enc (f (WordReader.read w))
def readThenMachine {α β} [Coding α] [Coding β] [WordReader α] {f : α → β} (pf : Poly f) :
    PolyComputes (readThen f) := totalProgram pf.program

theorem readThen_eq {α β} [Coding α] [Coding β] [WordReader α] (f : α → β) (v : α) :
    readThen f (enc v) = enc (f v) := by rw [readThen,WordReader.read_enc]

#print axioms siteWord_eq
#print axioms siteWordMachine
#print axioms allPrices_eq

end
end KMeansLP.GridEncoding

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansRuntime KMeansRuntime.Hard KMeansRuntime.StateWord KMeansRuntime.Centers KMeansBudget
open KMeansPhysicalCopies.GeneratedHistory KMeansPhysicalCopies.MachineInterop KMeansPhysicalCopies.GraphFromState
open KMeansLP.FieldMachines KMeansLP.MetricSolver KMeansLP.QueryBridge KMeansBoxQuery
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations

local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansStageB KMeansGridPrecision KMeansLinkedGrid KMeansClipHandoff KMeansGridHandoff
local instance (priority := high) {n : ℕ} : DecidableEq (Label (Fin n)) :=
  (@KMeansGridInput.labelOrder (Fin n) _).toDecidableEq


variable {ε : ℝ}

def startInput (A : FixedAccuracy ε) (w : List Bool) :=
  pairBits (finalWord A.grid w,pairBits (usedWord A.grid w,
    readThen allPrices (pairBits (siteWord A.error w,distWord w))))

def startInputMachine (A : FixedAccuracy ε) : PolyComputes (startInput A) :=
  by
    let prices := ((siteWordMachine A.error).pair distWordMachine).comp (readThenMachine allPrices_poly)
    let result := (finalWordMachine A.grid).pair ((usedWordMachine A.grid).pair prices)
    exact result

def readBits {α} [Coding α] [WordReader α] (f : α → List Bool) (w : List Bool) :=
  f (WordReader.read w)
def readBitsMachine {α} [Coding α] [WordReader α] {f : α → List Bool} (hf : Poly f) :
    PolyComputes (readBits f) := by
  let first := fromRecovery (WordReader.normalize (α:=α))
  let parse : Binary.PolyProgram id enc (WordReader.read (α:=α)) := first.recode id (fun _ => rfl) (fun _ => rfl)
  let run := (parse.comp hf.program).comp BooleanLists.unpackProgram
  exact toRecovery run

def firstState (A : FixedAccuracy ε) (w : List Bool) :=
  readBits (startBits (2^A.exponent)) (startInput A w)

def firstStateMachine (A : FixedAccuracy ε) : PolyComputes (firstState A) :=
  (startInputMachine A).comp (readBitsMachine (startBits_poly _))

variable (A : FixedAccuracy ε) (I : MetricInput) (G : Finset (Fin I.n))
    (hg : HardRestriction I.clients I.facilities I.k G)

abbrev slotsFor := explicitSlotRun A I.d I.rationalMetric I.clients G I.k (hardRestriction_hard hg)
    (solverStageInputs I A G hg)

include hg in
theorem distQuery : distWord (queryCode I G) = enc (distRows I.d) :=
  distWord_eq ⟨I,G,Finset.card_pos.mp (lt_trans I.positive (hardRestriction_big hg))⟩

set_option maxHeartbeats 800000 in
theorem firstState_slots :
    firstState A (queryCode I G) = stateWord (slotsFor A I G hg).numbered.initial := by
  let data := solverStageInputs I A G hg
  let B := explicitStars A I.d I.clients G I.k data.W
  let c := explicitCounts A I.d I.clients G I.k data
  have eq := startBits_exact B.facilities c Prod.fst I.d (slotsFor A I G hg)
    (explicit_used_sub A I.d I.rationalMetric I.clients G I.k (hardRestriction_hard hg) data)
    (by unfold slotsFor; rw [explicitSlotRun_eq]; rfl)
    (by intro j; unfold slotsFor; rw [explicitSlotRun_eq]; rfl)
  rw [firstState,startInput,physicalCounts_exact A I G hg,usedWord_exact A I G hg,
    siteWord_eq A I G hg,distQuery I G hg,pair_enc,readThen_eq,
    allPrices_eq _ Prod.fst I.d,pair_enc,pair_enc,readBits,WordReader.read_enc]
  exact eq

theorem transportGrid {β : Type} (f : ∀ m, PreparedRun (Fin m) (Fin I.n) (2^A.exponent) → β) :
    letI : MetricSpace (Fin I.n) := I.space
    let D := I.explicitGrids A (solverStageInputs I A)
    f _ (D.build G hg).run = f _ (slotsFor A I G hg).numbered := by
  let _ : MetricSpace (Fin I.n) := I.space
  have key : ∀ (n m : ℕ) (e : n = m)
      (R : RestrictedGrid (Fin m) (Fin I.n) I.d I.clients G I.k (2^A.exponent) A.error),
      f n (Eq.mpr (congrArg (fun n => RestrictedGrid (Fin n) (Fin I.n) I.d I.clients G I.k (2^A.exponent)
        A.error) e) R).run = f m R.run := by
    intro n m e R; subst e; rfl
  dsimp only
  unfold MetricInput.explicitGrids
  exact key _ _ (dite_eq_left hg) _

theorem firstState_exact :
    letI : MetricSpace (Fin I.n) := I.space
    let D := I.explicitGrids A (solverStageInputs I A)
    firstState A (queryCode I G) = stateWord (D.build G hg).run.initial :=
  (firstState_slots A I G hg).trans (transportGrid A I G hg (fun _ u => stateWord u.initial)).symm

#print axioms firstStateMachine
#print axioms firstState_exact

end
end KMeansLP.GridEncoding

