import OpenAIGridCentersContext
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput
open KMeansPhysicalGrid KMeansPhysicalCopies
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansRuntime KMeansRuntime.Hard KMeansRuntime.StateWord KMeansRuntime.Centers KMeansBudget
open KMeansPhysicalCopies.GeneratedHistory KMeansPhysicalCopies.MachineInterop KMeansPhysicalCopies.GraphFromState
open KMeansLP.FieldMachines KMeansLP.MetricSolver KMeansLP.QueryBridge KMeansBoxQuery
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations

variable {ε : ℝ} (A : RandomAccuracy ε) (I : MetricInput) (G : Finset (Fin I.n))
    (hg : HardRestriction I.clients I.facilities I.k G)

/-- At scale one the floor is the LP value divided by the number of clients plus one. -/
def boundAt (b : ℚ) (w : List Bool) :=
  b * (floorValue 1 w * ((countMask (clientMaskOf w) : ℚ)+1))

def boundWord (b : ℚ) (w : List Bool) := ratio (BinaryRational.encode (boundAt b w))

def boundMachine (b : ℚ) : PolyComputes (boundWord b) := by
  have hc : PolyComputes (fun w => BinaryRational.encode (countMask (clientMaskOf w):ℚ)) := by
    simpa only [value_bits] using RatOps.nat (countBits_computes clientMaskOf_computes)
  let m := RatOps.mul (RatOps.const b) (RatOps.mul (floorMachine 1) (RatOps.add hc (RatOps.const 1)))
  exact m.comp ratioMachine

theorem dual_specialize (data : I.StageInputs A.plan) :
    let D := I.explicitGrids A.plan data
    let W := (data G hg).W
    dualBound I A D G hg =
      dualValue I.clients G I.k (extendZero I.clients W.α) (extendZero G W.μ) W.rent := by
  let _ : MetricSpace (Fin I.n) := I.space
  let E := A.plan
  let read := fun (m : ℕ) (R : RestrictedGrid (Fin m) (Fin I.n) I.d I.clients G I.k (2^E.exponent) E.error) =>
    dualValue R.run.clients G I.k (extendZero R.run.clients R.lp.α) (extendZero G R.lp.μ) R.lp.rent
  have key : ∀ (n m : ℕ) (e : n = m)
      (R : RestrictedGrid (Fin m) (Fin I.n) I.d I.clients G I.k (2^E.exponent) E.error),
      read n (Eq.mpr (congrArg (fun n => RestrictedGrid (Fin n) (Fin I.n) I.d I.clients G I.k (2^E.exponent)
        E.error) e) R) = read m R := by
    intro n m e R; subst e; rfl
  dsimp only [dualBound]
  unfold MetricInput.explicitGrids
  refine (key _ _ ?_ _).trans ?_
  · exact dite_eq_left hg
  · rfl

theorem boundWord_eq :
    let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
    boundWord A.threshold (queryCode I G) = enc (A.threshold * dualBound I A D G hg) := by
  have hn := Finset.card_pos.mp (lt_trans I.positive (hardRestriction_big hg))
  have cm := queryClients I G
  have nz : (I.clients.card:ℚ)+1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  dsimp only
  rw [dual_specialize A I G hg (solverStageInputs I A.plan)]
  dsimp only [solverStageInputs]
  rw [boundWord,ratio_exact,boundAt,cm,countMask_mask,queryWord,
    floorValue_exact 1 I G hn,lpFloor,one_mul,div_mul_cancel₀ _ nz]
  rfl

#print axioms boundMachine
#print axioms boundWord_eq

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

abbrev AcceptInput := List Bool × ℕ × List Bool × Distances × ℚ

def eligibleSize (c : ℕ) (v : List Bool × ℕ) :=
  unaryLen (v.1.take v.2) ++ Centers.unary c

@[fun_prop] theorem eligibleSize_poly (c : ℕ) : Poly (eligibleSize c) := by
  unfold eligibleSize
  have t := Poly.comp (unaryLen_poly (α:=Bool)) Poly.list_take
  fun_prop (disch := assumption)

def acceptOut (c : ℕ) (v : AcceptInput) :=
  pairBits (v.1,pairBits (eligibleSize c (v.1,v.2.1),pairBits (v.2.2.1,
    pairBits (WordList.encode (v.2.2.2.1.map streamRats), QueryInput.ratWord v.2.2.2.2))))

@[fun_prop] theorem acceptOut_poly (c : ℕ) : Poly (acceptOut c) := by
  have ds : Poly (fun D : Distances => D.map streamRats) := by apply Poly.list_map <;> fun_prop
  unfold acceptOut
  fun_prop (disch := assumption)

theorem acceptOut_eq {n : ℕ} (C G : Finset (Fin n)) (D : Fin n → Fin n → ℚ) (k c : ℕ) (b : ℚ)
    (hk : k ≤ n) :
    acceptOut c (mask G,k,mask C,distRows D,b) = passCtxWord (passCtxOf G C D (k+c) b) := by
  have len : (mask G).length = n := List.length_ofFn
  rw [passCtxWord_eq,acceptOut,eligibleSize,unaryLen_eq,List.length_take,len,min_eq_left hk]
  simp only [passCtxOf,Centers.unary,List.replicate_add]
  rfl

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

variable {ε : ℝ} (A : RandomAccuracy ε) (I : MetricInput) (G : Finset (Fin I.n))
    (hg : HardRestriction I.clients I.facilities I.k G)

def acceptanceData (w : List Bool) :=
  pairBits (packBits (facMaskOf w),pairBits (kOf w,pairBits (packBits (clientMaskOf w),
    pairBits (distWord w,boundWord A.threshold w))))
def acceptWord (w : List Bool) :=
  readBits (acceptOut (A.plan.schedule.allowance A.plan.error)) (acceptanceData A w)

def acceptWordMachine : PolyComputes (acceptWord A) := by
  let v := distWordMachine.pair (boundMachine A.threshold)
  let c := (clientMaskOf_computes.comp packBitsMachine).pair v
  let w := (facMaskOf_computes.comp packBitsMachine).pair (kOf_computes.pair c)
  exact w.comp (readBitsMachine (acceptOut_poly _))

theorem acceptWord_eq :
    let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
    acceptWord A (queryCode I G) = passCtxWord (passCtxOf G I.clients I.d
      (I.k + A.plan.schedule.allowance A.plan.error) (A.threshold * dualBound I A D G hg)) := by
  have fac : facMaskOf (queryCode I G) = mask G := by
    rw [queryWord]; exact facMaskOf_restricted (tableOf I) G
  have k : kOf (queryCode I G) = enc I.k := by rw [queryWord]; exact kOf_restricted (tableOf I) G
  have hk : I.k ≤ I.n := I.capacity.trans (by simpa using Finset.card_le_univ I.facilities)
  dsimp only
  rw [acceptWord,acceptanceData,fac,k,queryClients,distQuery I G hg,boundWord_eq A I G hg,
    packBits,packBits,pair_enc,pair_enc,pair_enc,pair_enc,readBits,WordReader.read_enc]
  exact acceptOut_eq _ _ _ _ _ _ hk

#print axioms acceptWordMachine
#print axioms acceptWord_eq

end
end KMeansLP.GridEncoding

