import OpenAIGridInitialState
import ClaudeCentersPassMachine
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansRuntime KMeansRuntime.Hard KMeansRuntime.StateWord KMeansRuntime.Centers KMeansBudget
open KMeansPhysicalCopies.GeneratedHistory KMeansPhysicalCopies.MachineInterop KMeansPhysicalCopies.GraphFromState
open KMeansLP.FieldMachines KMeansLP.MetricSolver KMeansLP.QueryBridge KMeansBoxQuery
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations

abbrev RadiusArgs := (List ℕ × List Bool) × List ℚ × ℕ
def copyRead (d : ℕ) (v : RadiusArgs) (f t : ℕ) :=
  v.1.2[Layout.copyIndex v.1.1.length d (v.2.2+1) f t]?.getD false
def radiiValues (d : ℕ) (v : RadiusArgs) :=
  (List.range v.1.1.length).flatMap fun f =>
    ((List.range d).filter (copyRead d v f)).map fun _ => v.2.1[v.1.1[f]?.getD 0]?.getD 0

def radiiOf (d : ℕ) (v : (List ℕ × List Bool) × Distances) :=
  (List.range v.2.length).map fun i =>
    MaskProgram.maximum (radiiValues d (v.1,v.2[i]?.getD [],i))

@[fun_prop] theorem values_poly (d : ℕ) : Poly (radiiValues d) := by
  unfold radiiValues
  apply Poly.list_flatMap
  · apply Poly.list_map
    · fun_prop
    · apply Poly.list_filter
      · unfold copyRead Layout.copyIndex; fun_prop
      · fun_prop
  · exact Poly.comp Poly.list_indices (g:=fun v : RadiusArgs => v.1.1) (by fun_prop)

@[fun_prop] theorem radiiOf_poly (d : ℕ) : Poly (radiiOf d) := by
  unfold radiiOf
  apply Poly.list_map
  · apply Poly.comp MaskProgram.maximum_poly
    exact Poly.comp (values_poly d)
      (g:=fun v : ((List ℕ × List Bool) × Distances) × ℕ => (v.1.1,v.1.2[v.2]?.getD [],v.2)) (by fun_prop)
  · exact Poly.comp Poly.list_indices (g:=fun v : (List ℕ × List Bool) × Distances => v.2) (by fun_prop)

variable {m n d : ℕ} (U : PreparedRun (Fin m) (Fin n) d) (D : Fin n → Fin n → ℚ)
def siteListOf := List.ofFn fun f => (U.site f).val
def radiusArg (j : Fin n) : RadiusArgs :=
  ((siteListOf U,stateWord U.initial),List.ofFn (D j),j.val)

theorem copyRead_eq (j : Fin n) (f : Fin m) (t : Fin d) :
    copyRead d (radiusArg U D j) f t = true ↔ (f,t) ∈ U.initial.old j := by
  have b : Layout.copyIndex m d j.succ f t < (stateWord U.initial).length := by
    rw [stateWord_length]
    unfold Layout.copyIndex
    have := block_lt f t
    have h := Nat.mul_le_mul_right (m*d) j.succ.isLt
    rw [Nat.succ_mul] at h
    omega
  simp only [copyRead,radiusArg,siteListOf,List.length_ofFn]
  change ((stateWord U.initial)[Layout.copyIndex m d j.succ f t]?).getD false = true ↔ _
  rw [List.getElem?_eq_getElem b,Option.getD_some,stateWord_getElem,stateBit,Fin.cases_succ,decide_eq_true_eq]

theorem radiiValues_eq (j : Fin n) (q : ℚ) :
    q ∈ radiiValues d (radiusArg U D j) ↔ q ∈ (U.initial.old j).image (fun x => D j (U.site x.1)) := by
  rw [radiiValues,List.mem_flatMap,Finset.mem_image]
  have len : (radiusArg U D j).1.1.length = m := List.length_ofFn
  have val (f : Fin m) :
      (radiusArg U D j).2.1[(radiusArg U D j).1.1[f.val]?.getD 0]?.getD 0 = D j (U.site f) := by
    simp [radiusArg,siteListOf]
  rw [len]
  constructor
  · rintro ⟨f,hf,hq⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    obtain ⟨ht,hc⟩ := List.mem_filter.mp ht
    let a : Fin m := ⟨f,List.mem_range.mp hf⟩
    let b : Fin d := ⟨t,List.mem_range.mp ht⟩
    exact ⟨(a,b),(copyRead_eq U D j a b).mp hc,(val a).symm⟩
  · rintro ⟨⟨a,b⟩,hx,rfl⟩
    exact ⟨a,List.mem_range.mpr a.isLt,List.mem_map.mpr
      ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt,(copyRead_eq U D j a b).mpr hx⟩,val a⟩⟩

theorem radiiOf_eq :
    radiiOf d ((siteListOf U,stateWord U.initial),distRows D) = List.ofFn (U.radius D) := by
  simp only [radiiOf,distRows,List.length_ofFn,map_range_fin]
  apply congrArg List.ofFn
  funext j
  simp only [List.getElem?_ofFn,dite_eq_left j.isLt,Option.getD_some]
  change MaskProgram.maximum (radiiValues d (radiusArg U D j)) = _
  unfold PreparedRun.radius
  dsimp only
  split
  · exact MaskProgram.maximum_eq_finset _ _ _ (radiiValues_eq U D j)
  · rename_i h
    have e : radiiValues d (radiusArg U D j) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun q hq => h ⟨q,(radiiValues_eq U D j q).mp hq⟩
    rw [e]; rfl

#print axioms radiiOf_poly
#print axioms radiiOf_eq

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


variable {ε : ℝ} (A : FixedAccuracy ε) (I : MetricInput) (G : Finset (Fin I.n))
    (hg : HardRestriction I.clients I.facilities I.k G)

def selectSites (v : List ℕ × List ℕ) := v.2.map fun i => v.1[i]?.getD 0
@[fun_prop] theorem selectSites_poly : Poly selectSites := by
  unfold selectSites; apply Poly.list_map <;> fun_prop

theorem selectSites_exact {α : Type} [LinearOrder α] {n d : ℕ} (F : Finset α)
    (U : PreparedRun α (Fin n) d) (sub : U.usedLabelsC ⊆ F) :
    selectSites (F.sort.map (fun p => (U.site p).val),U.usedLabelsC.sort.map (fun a => F.sort.idxOf a)) =
      siteListOf U.numbered := by
  rw [selectSites,List.map_map]
  calc
    _ = U.usedLabelsC.sort.map (fun p => (U.site p).val) := by
      exact List.map_congr_left fun p hp => count_read F _ p (sub ((Finset.mem_sort _).mp hp))
    _ = _ := by rw [ranked_sort,List.map_ofFn]; rfl

def numberedSites (w : List Bool) :=
  readThen selectSites (pairBits (siteWord A.error w,usedWord A.grid w))

def numberedSitesMachine : PolyComputes (numberedSites A) :=
  ((siteWordMachine A.error).pair (usedWordMachine A.grid)).comp (readThenMachine selectSites_poly)

theorem numberedSites_exact :
    letI : MetricSpace (Fin I.n) := I.space
    let D := I.explicitGrids A (solverStageInputs I A)
    numberedSites A (queryCode I G) = enc (siteListOf (D.build G hg).run) := by
  dsimp only
  rw [transportGrid A I G hg (fun _ u => siteListOf u),numberedSites,
    siteWord_eq A I G hg,usedWord_exact A I G hg,pair_enc,readThen_eq]
  exact congrArg enc (selectSites_exact _ (slotsFor A I G hg)
    (explicit_used_sub A I.d I.rationalMetric I.clients G I.k (hardRestriction_hard hg)
      (solverStageInputs I A G hg)))

theorem first_rank {α : Type} [LinearOrder α] (F : Finset α) (a : α) (ha : a ∈ F)
    (low : ∀ b ∈ F,a ≤ b) : (rankEquiv F ⟨a,ha⟩).val = 0 := by
  let z : Fin F.card := ⟨0,Finset.card_pos.mpr ⟨a,ha⟩⟩
  have h : (⟨a,ha⟩ : F) ≤ F.orderIsoOfFin rfl z := low _ (F.orderIsoOfFin rfl z).property
  have le := (F.orderIsoOfFin rfl).symm.monotone h
  rw [OrderIso.symm_apply_apply] at le
  exact Nat.eq_zero_of_le_zero le

theorem fallback_exact :
    letI : MetricSpace (Fin I.n) := I.space
    let D := I.explicitGrids A (solverStageInputs I A)
    (D.build G hg).run.fallback.val = 0 := by
  dsimp only
  rw [transportGrid A I G hg (fun _ u => u.fallback.val)]
  let U := slotsFor A I G hg
  change (rankEquiv U.usedLabelsC ⟨U.fallback,Finset.mem_insert_self _ _⟩).val = 0
  apply first_rank
  intro b hb
  exact Finset.min'_le _ b (explicit_used_sub A I.d I.rationalMetric I.clients G I.k
    (hardRestriction_hard hg) (solverStageInputs I A G hg) b hb)

#print axioms numberedSites_exact
#print axioms fallback_exact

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

open KMeansPhysicalCopies.SparseOutput

@[fun_prop] theorem queryRat_poly : Poly QueryInput.ratWord := by
  have frm : Poly QueryInput.frame := by
    have e : QueryInput.frame = fun bs => pairBits (bs,[]) := by
      funext bs
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        rw [QueryInput.frame,ih]
        rfl
    rw [e]
    fun_prop
  have sign : Poly (fun q : ℚ => decide (q.num < 0)) := by
    have h : Poly (fun q : ℚ => decide (q < 0)) := by fun_prop
    simpa only [Rat.num_neg] using h
  change Poly (fun q : ℚ => QueryInput.ratWord q)
  simp only [QueryInput.ratWord,QueryInput.encodeNat_eq_bits]
  apply Poly.comp (g:=fun q : ℚ => (decide (q.num < 0),QueryInput.frame q.num.natAbs.bits ++ QueryInput.frame q.den.bits)) Poly.list_cons
  apply Poly.pair
  · exact sign
  · fun_prop (disch := assumption)

def streamRats (qs : List ℚ) := qs.flatMap QueryInput.ratWord
@[fun_prop] theorem streamRats_poly : Poly streamRats := by
  unfold streamRats; apply Poly.list_flatMap <;> fun_prop

def unaryLen {α : Type} (l : List α) := l.map (fun _ => true)
theorem unaryLen_eq {α : Type} (l : List α) : unaryLen l = Centers.unary l.length := by
  apply List.ext_getElem <;> simp [unaryLen,Centers.unary]
@[fun_prop] theorem unaryLen_poly {α : Type} [Coding α] [Inhabited α] : Poly (@unaryLen α) := by
  unfold unaryLen; apply Poly.list_map <;> fun_prop

abbrev CoreInput := List Bool × (List ℕ × List Bool) × Distances
def coreOut (d : ℕ) (v : CoreInput) :=
  pairBits (unaryLen v.1,pairBits (unaryLen v.2.1.1,pairBits (Centers.unary d,
    pairBits (v.2.1.1.flatMap fun _ => Centers.unary d,pairBits (v.1,pairBits (v.2.1.2,
    pairBits (streamRats (radiiOf d v.2),pairBits (Nat.bits 0,WordList.encode (v.2.1.1.map Nat.bits)))))))))

@[fun_prop] theorem coreOut_poly (d : ℕ) : Poly (coreOut d) := by
  have md : Poly (fun xs : List ℕ => xs.flatMap fun _ => Centers.unary d) := by
    apply Poly.list_flatMap <;> fun_prop
  have sites : Poly (fun xs : List ℕ => xs.map Nat.bits) := by apply Poly.list_map <;> fun_prop
  unfold coreOut
  fun_prop (disch := assumption)

theorem unaryBlock (d : ℕ) (xs : List ℕ) :
    (xs.flatMap fun _ => Centers.unary d) = Centers.unary (xs.length*d) := by
  induction xs with
  | nil => simp [Centers.unary]
  | cons a xs ih =>
    rw [List.flatMap_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm,Centers.unary,
      Centers.unary,Centers.unary,List.replicate_add]

theorem coreOut_eq {m n d} (U : PreparedRun (Fin m) (Fin n) d) (D : Fin n → Fin n → ℚ)
    (hf : U.fallback.val = 0) :
    coreOut d (KMeansHistory.mask U.clients,(siteListOf U,stateWord U.initial),distRows D) =
      ctxWord (Centers.ctxOf U D) := by
  rw [ctxWord_eq,coreOut]
  simp only [radiiOf_eq,unaryLen_eq,unaryBlock]
  simp only [siteListOf,List.length_ofFn,
    Centers.ctxOf,hf,KMeansHistory.mask,streamRats,List.flatMap_def]

#print axioms coreOut_poly
#print axioms coreOut_eq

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

variable {ε : ℝ} (A : FixedAccuracy ε) (I : MetricInput) (G : Finset (Fin I.n))
    (hg : HardRestriction I.clients I.facilities I.k G)

def packBits (bs : List Bool) := enc bs
def packBitsMachine : PolyComputes packBits := by
  let m := BooleanLists.packProgram
  exact toRecovery (m.recode id (fun _ => rfl) (fun _ => rfl))

def runInput (w : List Bool) :=
  pairBits (packBits (clientMaskOf w),
    pairBits (pairBits (numberedSites A w,packBits (firstState A w)),distWord w))
def coreWord (w : List Bool) := readBits (coreOut (2^A.exponent)) (runInput A w)

def coreWordMachine : PolyComputes (coreWord A) := by
  let j := clientMaskOf_computes.comp packBitsMachine
  let st := (firstStateMachine A).comp packBitsMachine
  let ctx := j.pair (((numberedSitesMachine A).pair st).pair distWordMachine)
  exact ctx.comp (readBitsMachine (coreOut_poly _))

theorem queryWord : queryCode I G = QueryInput.restrictedInput (tableOf I) G := by
  unfold QueryInput.restrictedInput queryCode
  rw [encode_tableOf,Format.pairBits_eq]
  rfl

theorem queryClients : clientMaskOf (queryCode I G) = KMeansHistory.mask I.clients := by
  rw [queryWord]
  exact clientMaskOf_restricted (tableOf I) G

theorem coreWord_eq :
    letI : MetricSpace (Fin I.n) := I.space
    let D := I.explicitGrids A (solverStageInputs I A)
    coreWord A (queryCode I G) = ctxWord (Centers.ctxOf (D.build G hg).run I.d) := by
  let _ : MetricSpace (Fin I.n) := I.space
  let D := I.explicitGrids A (solverStageInputs I A)
  have hc : clientMaskOf (queryCode I G) = KMeansHistory.mask (D.build G hg).run.clients := by
    rw [queryClients,(D.build G hg).clients]
  rw [coreWord,runInput,hc,numberedSites_exact A I G hg,firstState_exact A I G hg,distQuery I G hg,
    packBits,packBits,pair_enc,pair_enc,pair_enc,readBits,WordReader.read_enc]
  exact coreOut_eq _ _ (fallback_exact A I G hg)

#print axioms coreWordMachine
#print axioms coreWord_eq

end
end KMeansLP.GridEncoding

