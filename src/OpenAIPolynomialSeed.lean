import OpenAISeededRestriction
import FairMaskCount
import BinaryOutput

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansLP KMeansBudget KMeansRuntime KMeansRuntime.Sampler GraphFromState
open scoped Classical
noncomputable section

def queryPolynomial (A : RandomAccuracy ε) : Polynomial ℕ := (1+Polynomial.X^2)^A.depth

def coins (A : RandomAccuracy ε) (K : ℕ) : Polynomial ℕ :=
  queryPolynomial A * (Polynomial.C K * queryPolynomial A * (Polynomial.C A.plan.schedule.rounds * blockPolynomial A))

def finishMasks (I : MetricInput) (A : RandomAccuracy ε) (xs : List (List Bool × List Bool)) :=
  mask (finishTable I.d I.clients I.facilities I.k A.depth (A.plan.schedule.allowance A.plan.error)
    (xs.map (fun p => (readMask I.n p.1, readMask I.n p.2))))

def seededOutput (A : RandomAccuracy ε) (K : ℕ) (I : MetricInput) (bits : List Bool) : Option (List Bool) :=
  let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
  let W := (blockPolynomial A).eval I.encode.length
  let Q := queryList I.d I.facilities A.depth
  let fuel := K*Q.length
  let M := fuel * (A.plan.schedule.rounds*W)
  (collectWith (fun w => segment I A D (readMask I.n w) fuel W) (Q.map mask) (chunkRows M Q.length bits)).map (finishMasks I A)

theorem seededOutput_average (A : RandomAccuracy ε) (K : ℕ) (I : MetricInput) (H : Option (List Bool) → ℝ) :
    let L := (coins A K).eval I.encode.length
    (∑ s : Fin L → Bool, H (seededOutput A K I (List.ofFn s)))/(2:ℝ)^L =
      expect (inputLaw A K I) (fun o => H (o.map mask)) := by
  let : MetricSpace (Fin I.n) := I.space
  let D := I.explicitGrids A.plan (solverStageInputs I A.plan)
  let Q := queryList I.d I.facilities A.depth
  let fuel := K*Q.length
  let W := (blockPolynomial A).eval I.encode.length
  let M := fuel*(A.plan.schedule.rounds*W)
  let draw := generatedCall A I.d (fun _ _ => rfl) I.clients I.facilities I.k D.count D.build fuel
  let fW := fun w => segment I A D (readMask I.n w) fuel W
  have hf (G) (_hg : G ∈ Q) (F : Option (List Bool) → ℝ) :
      (∑ s : Fin M → Bool, F (fW (mask G) (List.ofFn s)))/(2:ℝ)^M = expect (draw G) (fun o => F (o.map mask)) := by
    simpa only [fW,readMask_mask] using segment_law I A D G fuel M F le_rfl
  have hf' (xs : List (Finset (Fin I.n) × Finset (Fin I.n))) :
      finishMasks I A (xs.map (fun p => (mask p.1,mask p.2))) =
        mask (finishTable I.d I.clients I.facilities I.k A.depth (A.plan.schedule.allowance A.plan.error) xs) := by
    simp [finishMasks,List.map_map,Function.comp_def,readMask_mask]
  have hq : Q.length ≤ (queryPolynomial A).eval I.encode.length := by
    simpa only [queryPolynomial,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X]
      using queryList_length_le I A.depth
  have fits : Q.length * M ≤ (coins A K).eval I.encode.length := by
    simp only [coins,Polynomial.eval_mul,Polynomial.eval_C,M,fuel,W]
    exact Nat.mul_le_mul hq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hq))
  exact drawExact_law_seed draw mask fW mask M I.d I.clients I.facilities I.k A.depth
    (A.plan.schedule.allowance A.plan.error) hf (finishMasks I A) mask hf' H _ fits

/-- Runs the same total word function on every encoded instance and bit tape.
Malformed instance words and failed attempts both yield the empty word. -/
def wordRun (A : RandomAccuracy ε) (K : ℕ) (word : List Bool) : List Bool :=
  ((unframe word).bind fun p => (decodeInput p.1).bind fun I => seededOutput A K I p.2).getD []

theorem wordRun_eq (A : RandomAccuracy ε) (K : ℕ) (I : MetricInput) (bits : List Bool) :
    wordRun A K (frame I.encode ++ bits) = (seededOutput A K I bits).getD [] := by
  simp only [wordRun,unframe_frame,Option.bind_some,decodeInput_encode]

/-- Every random-seed clause of the requested target for one fixed polynomial
and one run function per accuracy. Bit-time of the whole function is separate. -/
theorem polynomial_seed_guarantee (ε : ℝ) (hp : 0 < ε) :
    ∃ (A : RandomAccuracy ε) (K : ℕ), ∀ I : MetricInput,
      let L := (coins A K).eval I.encode.length
      let out := fun s : Fin L → Bool => wordRun A K (frame I.encode ++ List.ofFn s)
      (∀ s, out s = [] ∨ I.goodKMeansMask ε (out s)) ∧
        2*Fintype.card (Fin L → Bool) ≤ 3*(Finset.univ.filter (fun s => out s ≠ [])).card := by
  obtain ⟨A,K,h⟩ := input_guarantee ε hp
  refine ⟨A,K,fun I => ?_⟩
  obtain ⟨timeout,good⟩ := h I
  have maskGood : ∀ w T, (w,some T) ∈ (inputLaw A K I).atoms → I.goodKMeansMask ε (mask T) := by
    intro w T hit
    obtain ⟨sub,card,bill⟩ := good w T hit
    simpa only [MetricInput.goodKMeansMask,readMask_mask] using And.intro (mask_length T) ⟨sub,card,bill⟩
  simpa only [wordRun_eq] using mask_count_of_average I (inputLaw A K I) timeout maskGood _
    (fun s => seededOutput A K I (List.ofFn s)) (seededOutput_average A K I)

/-- A word machine may choose any behavior outside the exact-length tapes of valid instances. -/
theorem target_of_word_implementation
    (impl : ∀ (ε : ℝ), 0 < ε → ∀ (A : RandomAccuracy ε) (K : ℕ),
      ∃ (f : List Bool → List Bool) (B : Turing.TM2ComputableInPolyTime bitEncoding bitEncoding f),
      (∀ a, Finite (B.tm.Γ a)) ∧ ∀ (I : MetricInput) (s : Fin ((coins A K).eval I.encode.length) → Bool),
        f (frame I.encode ++ List.ofFn s) = wordRun A K (frame I.encode ++ List.ofFn s)) :
    RandomizedMetricKMeansTarget := by
  intro ε hp
  obtain ⟨A,K,checked⟩ := polynomial_seed_guarantee ε hp
  obtain ⟨f,B,finite,agrees⟩ := impl ε hp A K
  refine ⟨coins A K,f,B,finite,fun I => ?_⟩
  simpa only [agrees I] using checked I

#print axioms target_of_word_implementation
#print axioms seededOutput_average
#print axioms polynomial_seed_guarantee
end
end KMeansPhysicalCopies.GeneratedHistory
