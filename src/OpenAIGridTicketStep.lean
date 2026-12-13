import OpenAIGridCentersContext
import OpenAIContextRound
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansRuntime KMeansRuntime.Hard KMeansRuntime.StateWord KMeansRuntime.Centers KMeansBudget
open KMeansPhysicalCopies.GeneratedHistory KMeansPhysicalCopies.MachineInterop KMeansPhysicalCopies.GraphFromState
open KMeansLP.FieldMachines KMeansLP.MetricSolver KMeansLP.QueryBridge KMeansBoxQuery
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations
open RationalPhysicalKernel

abbrev TransitionInput := Distances × ℕ × List Bool
variable {d : ℕ}

def clipD (M : Distances) (i j : ℕ) :=
  if decide (i = j) then 0 else max 0 (atPair M i j)

def repaired (M : Distances) :=
  (List.range M.length).map fun i => (List.range M.length).map fun j => clipD M i j

def safeGeometry (M : Distances) : KMeansPhysicalCopies.Geometry (Fin M.length) where
  d i j := clipD M i j
  nonnegative i j := by unfold clipD; split <;> simp
  diagonal i := by simp [clipD]

@[fun_prop] theorem repaired_poly : Poly repaired := by
  unfold repaired
  apply Poly.list_map
  · apply Poly.list_map
    · unfold clipD atPair atRat; fun_prop
    · exact Poly.comp Poly.list_indices (g:=fun v : Distances × ℕ => v.1) (by fun_prop)
  · exact Poly.list_indices

theorem repaired_eq (M : Distances) :
    repaired M = distRows (safeGeometry M).d := by
  simp only [repaired,map_range_fin,distRows]; rfl

theorem repaired_fixed {m} (g : KMeansPhysicalCopies.Geometry (Fin m)) :
    repaired (distRows g.d) = distRows g.d := by
  simp only [repaired,distRows,List.length_ofFn,map_range_fin]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  by_cases e : i = j
  · subst i; simp [clipD,g.diagonal]
  · have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
    simp [clipD,ne,atPair,atRat,max_eq_right (g.nonnegative i j)]

def readCopies (m d : ℕ) (bits : List Bool) : Finset (Copy (Fin m) d) :=
  Finset.univ.filter fun z => bits[(finProdFinEquiv z).val]?.getD false

theorem view_readCopies (m d : ℕ) (bits : List Bool) (h : bits.length = m*d) :
    CopyList.view (readCopies m d bits) = bits := by
  apply List.ext_getElem
  · simpa only [CopyList.view,SparseGraph.ListOperation.setView,List.length_ofFn] using h.symm
  · intro i hi hj
    simp only [CopyList.view,SparseGraph.ListOperation.setView,List.getElem_ofFn,
      Finset.mem_map_equiv,readCopies,Finset.mem_filter,Finset.mem_univ,true_and,
      Equiv.apply_symm_apply,List.getElem?_eq_getElem hj,Option.getD_some]
    simp

theorem activeLength {m} (T : Finset (Copy (Fin m) d)) :
    (CopyList.active (CopyList.view T)).length = T.card := by
  rw [CopyList.active_view,List.length_ofFn]

def spare (C : Clock d) : Request :=
  ⟨⟨1,d,Finset.univ,⟨fun _ _ => 0,fun _ _ => le_rfl,fun _ => rfl⟩,C,by
    simp [Copy]⟩,[]⟩

def goodStep (d R : ℕ) (v : TransitionInput) :=
  let bits := v.2.2.take (v.1.length*d)
  decide (v.2.1 < R) && decide (bits.length = v.1.length*d) && decide (d ≤ (CopyList.active bits).length)

@[fun_prop] theorem goodStep_poly (d R : ℕ) : Poly (goodStep d R) := by
  have t : Poly (fun v : TransitionInput => v.2.2.take (v.1.length*d)) :=
    Poly.comp Poly.list_take (Poly.pair (by fun_prop) (by fun_prop))
  have a := Poly.comp CopyList.active_poly t
  unfold goodStep
  fun_prop (disch := assumption)

variable (C : ℕ → Clock d) (R : ℕ)

def clocksOf := List.ofFn fun i : Fin R => clockData (C i)
def safeRaw (v : TransitionInput) :=
  if goodStep d R v then makeRequest d ((repaired v.1,clocksOf C R),v.2)
  else (spare (C 0)).raw

@[fun_prop] theorem safeRaw_poly : Poly (safeRaw C R) := by
  unfold safeRaw
  apply Poly.ite
  · exact goodStep_poly d R
  · exact Poly.comp (makeRequest_poly d) (g:=fun v : TransitionInput => ((repaired v.1,clocksOf C R),v.2)) (by fun_prop)
  · fun_prop

#print axioms safeRaw_poly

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
open RationalPhysicalKernel

variable {d : ℕ} (C : ℕ → Clock d) (R : ℕ)

theorem safeRaw_realized (v : TransitionInput) : ∃ r : Request, safeRaw C R v = r.raw := by
  unfold safeRaw
  split
  · rename_i h
    let bits := v.2.2.take (v.1.length*d)
    let T := readCopies v.1.length d bits
    simp only [goodStep,Bool.and_eq_true,decide_eq_true_eq] at h
    have e : CopyList.view T = bits := view_readCopies _ _ _ h.1.2
    have mass : d ≤ T.card := by rw [←activeLength T,e]; exact h.2
    let s : GraphFromState.State := ⟨v.1.length,d,T,safeGeometry v.1,C v.2.1,mass⟩
    refine ⟨⟨s,[v.2.2.drop (v.1.length*d)]⟩,?_⟩
    have len : (repaired v.1).length = v.1.length := by simp [repaired]
    simp only [makeRequest,clocksOf,List.getElem?_ofFn,dite_eq_left h.1.1,Option.getD_some,
      len,Request.raw,Request.word,GraphFromState.State.input,CopyGraphProgram.Input.raw,s,
      clockData,e,List.flatten_cons,List.flatten_nil,List.append_nil,bits,List.take_append_drop]
    rw [repaired_eq]
    rfl
  · exact ⟨spare (C 0),rfl⟩

def restoreRequest (v : TransitionInput) : Request := (safeRaw_realized C R v).choose

def stepsWord (p q : ℕ) :=
  (Branch.physicalRoundStream d p q ∘ fun r : Request => Ticket.atomsWord r.outerAtoms) ∘ restoreRequest C R

def stepsProgram (p q : ℕ) : Binary.PolyProgram enc id (stepsWord C R p q) :=
  by
    let a : Binary.PolyProgram enc (fun r : Request => enc r.raw) (restoreRequest C R) :=
      (safeRaw_poly C R).program.recode id (fun _ => rfl)
        (fun v => congrArg enc (safeRaw_realized C R v).choose_spec)
    let m := a.comp (roundProgram d p q)
    exact m

theorem safeRaw_exact (x : PhysicalInput d) (t : ℕ) (ht : t < R) (hc : x.clock = C t) :
    safeRaw C R (distRows x.geom.d,t,stateWord x.st) = x.request.val.raw := by
  have masklen : (CopyList.view x.st.active).length = x.m*d := by
    simp only [CopyList.view,SparseGraph.ListOperation.setView,List.length_ofFn]
  have mask : (stateWord x.st).take (x.m*d) = CopyList.view x.st.active := by
    rw [←x.request_word,Request.word,←masklen]
    exact List.take_left
  have g : goodStep d R (distRows x.geom.d,t,stateWord x.st) = true := by
    simp only [goodStep,distRows,List.length_ofFn,mask,masklen,activeLength,
      Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨ht,trivial⟩,x.st.mass⟩
  let v : ScheduledInput d := ⟨x,t,clocksOf C R,by
    simp only [clocksOf,List.getElem?_ofFn,dite_eq_left ht,hc]⟩
  rw [safeRaw,ite_eq_left g,repaired_fixed]
  exact v.request_eq

#print axioms safeRaw_realized
#print axioms safeRaw_exact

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
open RationalPhysicalKernel


theorem halt_unique {σ : Type} {step : σ → Option σ} {a b c : σ}
    (h : StateTransition.EvalsTo step a (some b)) (k : StateTransition.EvalsTo step a (some c))
    (hb : step b = none) (hc : step c = none) : b = c := by
  let f : Option σ → Option σ := flip Bind.bind step
  have stop (u : σ) (hu : step u = none) (n : ℕ) : f^[n+1] (some u) = none := by
    induction n with
    | zero => exact hu
    | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
  rcases lt_trichotomy h.steps k.steps with l|l|l
  · have eq := k.evals_in_steps
    change f^[k.steps] (some a) = _ at eq
    rw [show k.steps = (k.steps-h.steps-1+1)+h.steps by omega,Function.iterate_add_apply,
      show f^[h.steps] (some a) = some b from h.evals_in_steps,stop b hb] at eq
    contradiction
  · have eq := h.evals_in_steps
    rw [l,k.evals_in_steps] at eq
    exact (Option.some.inj eq).symm
  · have eq := h.evals_in_steps
    change f^[h.steps] (some a) = _ at eq
    rw [show h.steps = (h.steps-k.steps-1+1)+k.steps by omega,Function.iterate_add_apply,
      show f^[k.steps] (some a) = some c from k.evals_in_steps,stop c hc] at eq
    contradiction

theorem outputs_unique (tm : Turing.FinTM2) {s : List (tm.Γ tm.k₀)} {a b : List (tm.Γ tm.k₁)}
    {m n} (ha : Turing.TM2OutputsInTime tm s (some a) m)
    (hb : Turing.TM2OutputsInTime tm s (some b) n) : a = b := by
  have eq := halt_unique (step:=tm.step) (b:=Turing.haltList tm a) (c:=Turing.haltList tm b)
    ha.toEvalsTo hb.toEvalsTo rfl rfl
  have e := congrArg (fun x : tm.Cfg => x.stk tm.k₁) eq
  simpa [Turing.haltList] using e

theorem program_respects {α : Type} {ea : α → List Bool} {f : α → List Bool}
    (P : Binary.PolyProgram ea id f) (a b : α) (h : ea a = ea b) : f a = f b := by
  have e := P.outputs a
  rw [h] at e
  exact outputs_unique P.machine.tm e (P.outputs b)

#print axioms program_respects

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
open RationalPhysicalKernel

variable {d : ℕ} (C : ℕ → Clock d) (R : ℕ) (p q : ℕ)

def totalStream (w : List Bool) :=
  stepsWord C R p q (WordReader.read (α:=TransitionInput) w)

def totalStreamMachine : PolyComputes (totalStream C R p q) := by
  let first := fromRecovery (WordReader.normalize (α:=TransitionInput))
  let parse : Binary.PolyProgram id enc (WordReader.read (α:=TransitionInput)) :=
    first.recode id (fun _ => rfl) (fun _ => rfl)
  let m := parse.comp (stepsProgram C R p q)
  exact toRecovery m

def feedStep (w : List Bool) :=
  pairBits (extractPrefix w,pairBits (extractPrefix (discardPrefix w),
    packBits (discardPrefix (discardPrefix w))))
def feedMachine : PolyComputes feedStep :=
  extractPrefix_computes.pair ((discardPrefix_computes.comp extractPrefix_computes).pair
    ((discardPrefix_computes.comp discardPrefix_computes).comp packBitsMachine))

def ticketStep := Ticket.weightsTableWord ∘ (totalStream C R p q ∘ feedStep)

def ticketMachine : PolyComputes (ticketStep C R p q) :=
  by
    let m := (feedMachine.comp (totalStreamMachine C R p q)).comp Ticket.weightsTableWord_computes
    exact m

theorem feedStep_eq (M : Distances) (t : ℕ) (w : List Bool) :
    feedStep (pairBits (enc M,pairBits (t.bits,w))) = enc (M,t,w) := by
  simp only [feedStep,extractPrefix_pairBits,discardPrefix_pairBits,packBits]
  change pairBits (enc M,pairBits (enc t,enc w)) = _
  rw [pair_enc,pair_enc]

theorem ticketStep_eq (x : PhysicalInput d) (t : ℕ) (ht : t < R) (hc : x.clock = C t) :
    ticketStep C R p q (pairBits (enc (distRows x.geom.d),pairBits (t.bits,stateWord x.st))) =
      Sampler.tableWord (Ticket.ticketTableOf (x.request.val.successors d p q)) := by
  let v : TransitionInput := (distRows x.geom.d,t,stateWord x.st)
  have e : (restoreRequest C R v).raw = x.request.val.raw :=
    (safeRaw_realized C R v).choose_spec.symm.trans (safeRaw_exact C R x t ht hc)
  have eq := program_respects (roundProgram d p q) _ _ (congrArg enc e)
  rw [ticketStep,Function.comp_apply,Function.comp_apply,feedStep_eq,totalStream,WordReader.read_enc]
  change Ticket.weightsTableWord (stepsWord C R p q v) = _
  have s : stepsWord C R p q v = Ticket.weightStreamWord (x.request.val.successors d p q) :=
    eq.trans (x.request.val.round_eq d p q)
  rw [s,Ticket.weightsTableWord_weightStreamWord]
  rfl

#print axioms ticketMachine
#print axioms ticketStep_eq

end
end KMeansLP.GridEncoding

