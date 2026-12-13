import OpenAIFinishingMachineBridge
import ClaudeGuessBridge
import ClaudeFieldLib
import OAI.Combinatorics.KMedianRecovery.Sampling.SeedTensor
import ClaudeGuessMachine
import ClaudeFinishMachine
import ClaudeSamplerMachine
import ClaudeFormatCompose

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansLP KMeansBudget KMeansRuntime Sampler Hard Format Finish GraphFromState
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations
open KMeansLP.FieldMachines
open scoped Classical
noncomputable section

private theorem copies_ones (m n : ℕ) :
    RepeatedAppend.copies m (List.replicate n true) = List.replicate (m*n) true := by
  induction m with
  | zero => simp [RepeatedAppend.copies]
  | succ m ih => rw [RepeatedAppend.copies, ih, List.replicate_append_replicate, Nat.succ_mul]

private def shapeWord (gs : List Bool → List Bool) (P : Polynomial ℕ) (e : List Bool) :=
  let u := lenUnary (gs e)
  WordList.cons u (WordList.cons (List.replicate (u.length * P.eval e.length) true) [])

private def shapeMachine {gs : List Bool → List Bool} (hg : PolyComputes gs) (P : Polynomial ℕ) :
    PolyComputes (shapeWord gs P) := by
  let counter := PolynomialCounter.choose P
  have one := UnaryResources.copy_computes counter.computes (const_computes [true])
  have row := UnaryResources.copy_computes (lenUnary_computes hg) one
  have h := WordList.cons_computes (lenUnary_computes hg) (WordList.cons_computes row (const_computes []))
  convert h using 1
  funext e
  change _ = WordList.cons _ (WordList.cons (RepeatedAppend.copies _ (RepeatedAppend.copies _ (List.replicate 1 true))) [])
  rw [copies_ones,counter.word_length,Nat.mul_one,copies_ones]
  rfl

private theorem shape_exact {gs : List Bool → List Bool} (P : Polynomial ℕ) (e : List Bool)
    (qs : List (List Bool)) (hq : gs e = WordList.encode qs) :
    shapeWord gs P e = BinarySeed.shape [qs.length, qs.length * P.eval e.length] := by
  simp only [shapeWord,hq,lenUnary_encode,List.length_replicate,BinarySeed.shape,List.map_cons,List.map_nil,WordList.encode]

/-- Agreement required of a single query processor. The other machines enumerate all queries,
allocate their segments of the bit tape, collect answers and choose the final centers. -/
def QueryAgreement (A : RandomAccuracy ε) (K : ℕ) (q : List Bool → List Bool) : Prop :=
  ∀ (I : MetricInput),
    let Q := queryList I.d I.facilities A.depth
    let W := (blockPolynomial A).eval I.encode.length
    let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
    ∀ g ∈ Q.map (queryCode I), ∀ s,
      q (pairBits (I.encode,pairBits (g,s))) =
        encodeOutcome (segment I A D (readMask I.n (restWord g)) (K*Q.length) W s)

private def perQuery (A : RandomAccuracy ε) (K : ℕ) : Polynomial ℕ :=
  Polynomial.C (K*A.plan.schedule.rounds) * blockPolynomial A

private theorem frame_eq (w : List Bool) : frame w = Sampler.frameWord w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [frame,Sampler.frameWord,ih]

/-- A polynomial machine for one restriction suffices for the complete randomized target. -/
theorem target_of_query_machine
    (impl : ∀ (ε : ℝ), 0 < ε → ∀ (A : RandomAccuracy ε) (K : ℕ),
      ∃ (q : List Bool → List Bool), Nonempty (PolyComputes q) ∧ QueryAgreement A K q) :
    RandomizedMetricKMeansTarget := by
  apply target_of_word_implementation
  intro ε hp A K
  obtain ⟨q,⟨hq⟩,agree⟩ := impl ε hp A K
  let gs := Guess.guessWord A.depth
  let hg := Guess.guessWord_computes A.depth
  let hs := shapeMachine hg (perQuery A K)
  let c := A.plan.schedule.allowance A.plan.error
  let hf := finM_computes A.depth c
  refine ⟨_,seedRunMachine id_computes hg hs hq hf,seedRunMachine_finite _ _ _ _ _,?_⟩
  intro I s
  let Q := queryList I.d I.facilities A.depth
  let words := Q.map (queryCode I)
  let W := (blockPolynomial A).eval I.encode.length
  let M := K*Q.length*(A.plan.schedule.rounds*W)
  have he : gs I.encode = WordList.encode words := by
    rw [Format.wordListEncode_eq]
    exact Guess.guessWord_encode I A.depth
  have hl : words.length = Q.length := List.length_map _
  have shape : shapeWord gs (perQuery A K) I.encode = BinarySeed.shape [words.length,M] := by
    rw [shape_exact _ _ _ he]
    congr 2
    simp only [hl,perQuery,Polynomial.eval_mul,Polynomial.eval_C,M,W]
    ac_rfl
  have e := seedRun_frame (ctxM:=id) (gsM:=gs) (shapeM:=shapeWord gs (perQuery A K))
    (qM:=q) (finM:=finM A.depth c) I.encode words M he shape (agree I) (List.ofFn s)
  rw [wordRun_eq,←machineOutput_eq,frame_eq]
  rw [e]
  have finish (xs) : finM A.depth c (WordList.encode (xs.map pairBits)) = finishOf A.depth c xs :=
    finM_pairs _ _ _
  simp only [finish,hl]
  rfl

#print axioms target_of_query_machine
end
end KMeansPhysicalCopies.GeneratedHistory
