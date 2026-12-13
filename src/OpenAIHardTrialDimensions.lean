import OpenAIRestrictionMachineReduction

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansLP KMeansBudget KMeansRuntime Sampler Hard Format Finish GraphFromState StateWord
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine BinaryArithmetic WordOperations
open KMeansLP.FieldMachines
noncomputable section

private def unary (P : Polynomial ℕ) (e : List Bool) := List.replicate (P.eval e.length) true

private def unaryMachine (P : Polynomial ℕ) : PolyComputes (unary P) := by
  let counter := PolynomialCounter.choose P
  have m := UnaryResources.copy_computes counter.computes (const_computes [true])
  convert m using 1
  funext e
  change _ = RepeatedAppend.copies _ (List.replicate 1 true)
  rw [UnaryResources.copies_replicate,counter.word_length,Nat.mul_one]
  rfl

def capPolynomial (A : RandomAccuracy ε) : Polynomial ℕ :=
  let D := Polynomial.C (2^A.plan.exponent)
  Polynomial.C (2*A.plan.schedule.rounds+1) + (Polynomial.X+1)*((Polynomial.X*D+4)*D)

theorem cap_exact (A : RandomAccuracy ε) (N : ℕ) : (capPolynomial A).eval N =
    2*A.plan.schedule.rounds+1+stateWordBound (2^A.plan.exponent) N := by
  simp [capPolynomial,stateWordBound]

def capWord (A : RandomAccuracy ε) := unary (capPolynomial A)
def capWordMachine (A : RandomAccuracy ε) : PolyComputes (capWord A) := unaryMachine _
theorem capWord_length (A : RandomAccuracy ε) (e : List Bool) :
    (capWord A e).length = 2*A.plan.schedule.rounds+1+stateWordBound (2^A.plan.exponent) e.length := by
  rw [capWord,unary,List.length_replicate,cap_exact]

/-- Tape dimensions for one path and for all retry attempts associated to a restriction. -/
def pathShape (A : RandomAccuracy ε) (e : List Bool) :=
  WordList.cons (List.replicate A.plan.schedule.rounds true)
    (WordList.cons (unary (blockPolynomial A) e) [])
def pathShapeMachine (A : RandomAccuracy ε) : PolyComputes (pathShape A) :=
  WordList.cons_computes (const_computes _) (WordList.cons_computes (unaryMachine _) (const_computes []))

theorem pathShape_exact (A : RandomAccuracy ε) (e : List Bool) :
    pathShape A e = BinarySeed.shape [A.plan.schedule.rounds,(blockPolynomial A).eval e.length] := rfl

def attemptShape (A : RandomAccuracy ε) (K : ℕ) (w : List Bool) :=
  let e := extractPrefix w
  let u := lenUnary (Guess.guessWord A.depth e)
  WordList.cons (RepeatedAppend.copies K u)
    (WordList.cons (unary (Polynomial.C A.plan.schedule.rounds * blockPolynomial A) e) [])

def attemptShapeMachine (A : RandomAccuracy ε) (K : ℕ) : PolyComputes (attemptShape A K) := by
  let count := lenUnary_computes (Guess.guessWord_computes A.depth)
  have size := UnaryResources.copy_computes (const_computes (List.replicate K true)) count
  let width := unaryMachine (Polynomial.C A.plan.schedule.rounds * blockPolynomial A)
  have inner := WordList.cons_computes size (WordList.cons_computes width (const_computes []))
  have machine := extractPrefix_computes.comp inner
  convert machine using 1
  funext w
  simp only [attemptShape,Function.comp_def,List.length_replicate]

theorem attemptShape_exact (I : MetricInput) (A : RandomAccuracy ε) (K : ℕ) (g : List Bool) :
    attemptShape A K (pairBits (I.encode,g)) =
      BinarySeed.shape [K*(queryList I.d I.facilities A.depth).length,
        A.plan.schedule.rounds*(blockPolynomial A).eval I.encode.length] := by
  dsimp only [attemptShape]
  rw [extractPrefix_pairBits,Guess.guessWord_encode,←Format.wordListEncode_eq,lenUnary_encode,
    UnaryResources.copies_replicate,List.length_map]
  simp only [unary,Polynomial.eval_mul,Polynomial.eval_C,BinarySeed.shape,List.map_cons,List.map_nil,WordList.encode]

#print axioms attemptShapeMachine
#print axioms attemptShape_exact
end
end KMeansPhysicalCopies.GeneratedHistory
