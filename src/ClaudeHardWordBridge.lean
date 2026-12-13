import ClaudeHardWord
import ClaudeHardBridge

/-!
# The hard test and the empty answer on the query code of an instance

Project Lean 4.20.1. `ClaudeHardWord` is compiled from the same source on this toolchain and on
OpenAI's pinned Lean 4.34.1, where `ClaudeHardCompose` proves that the hard machines compute
`hardWord` and `easyWord`. The query code of a restriction `G` of an instance `I` is
`queryCode I G = pairWord I.encode (mask G)`: the instance word paired with the restriction mask.

* `encode_pairWord`: the instance word is the pair of the binary `n` and of the pair of the binary
  `k` and the body (masks, then distances).
* `hardWord_code` (**first theorem**): on the query code, `hardWord` decides
  `HardRestriction I.clients I.facilities I.k G`, for any decision procedure.
* `easyWord_code`: on the query code, `easyWord` is the mask of the empty set.
-/

namespace KMeansRuntime.Hard
open KMeansRuntime.Format KMeansHistory KMeansPhysicalCopies

/-- The project's frame of `ClaudeQueryInput` is the frame of the sampler. -/
theorem queryFrame_eq : KMeansLP.QueryInput.frame = Sampler.frameWord := by
  funext v
  induction v with
  | nil => rfl
  | cons b bs ih => simp only [KMeansLP.QueryInput.frame, Sampler.frameWord, ih]

theorem bitsValue_encodePosNum (p : PosNum) :
    bitsValue (Computability.encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit1 p ih =>
    simp only [Computability.encodePosNum, bitsValue, ih, PosNum.cast_bit1, Bool.toNat_true]
    omega
  | bit0 p ih =>
    simp only [Computability.encodePosNum, bitsValue, ih, PosNum.cast_bit0, Bool.toNat_false]
    omega

/-- The binary digits of the instance's numbers are read back by `bitsValue`. -/
theorem bitsValue_encodeNat (n : ℕ) : bitsValue (Computability.encodeNat n) = n := by
  rw [Computability.encodeNat]
  cases h : (n : Num) with
  | zero =>
    have : ((n : Num) : ℕ) = ((0 : Num) : ℕ) := by rw [h]; rfl
    simp only [Num.to_of_nat, Num.cast_zero] at this
    subst this
    rfl
  | pos p =>
    have : ((n : Num) : ℕ) = ((Num.pos p : Num) : ℕ) := by rw [h]
    simp only [Num.to_of_nat, Num.cast_pos] at this
    rw [Computability.encodeNum, bitsValue_encodePosNum, this]

/-- The query code of a restriction: the instance word paired with the restriction mask. -/
def queryCode (I : MetricInput) (G : Finset (Fin I.n)) : List Bool :=
  pairWord I.encode (KMeansLP.QueryInput.mask G)

/-- The instance word is a pair: the binary `n`, then the pair of the binary `k` and the body. -/
theorem encode_pairWord (I : MetricInput) :
    I.encode = pairWord (Computability.encodeNat I.n) (pairWord (Computability.encodeNat I.k)
      (KMeansLP.QueryInput.mask I.clients ++ (KMeansLP.QueryInput.mask I.facilities ++
        ((KMeansLP.QueryBridge.tableOf I).matrix.map KMeansLP.QueryInput.rowEncoding).flatten))) := by
  rw [← KMeansLP.QueryBridge.encode_tableOf, KMeansLP.QueryInput.Table.encode, pairWord_eq_frame,
    pairWord_eq_frame, queryFrame_eq]
  simp only [List.append_assoc]
  rfl

private theorem readers_code (I : MetricInput) (G : Finset (Fin I.n)) :
    budgetWord (queryCode I G) = Computability.encodeNat I.k ∧
      clientWord (queryCode I G) = KMeansLP.QueryInput.mask I.clients ∧
      facilityWord (queryCode I G) = KMeansLP.QueryInput.mask I.facilities ∧
      restrictionWord (queryCode I G) = KMeansLP.QueryInput.mask G := by
  have hr : restrictionWord (queryCode I G) = KMeansLP.QueryInput.mask G := by
    rw [restrictionWord, queryCode, restWord_pairWord]
  have hm : metricWord (queryCode I G) = I.encode := by
    rw [metricWord, queryCode, firstWord_pairWord]
  have hb : bodyWord (queryCode I G) = KMeansLP.QueryInput.mask I.clients ++
      (KMeansLP.QueryInput.mask I.facilities ++
        ((KMeansLP.QueryBridge.tableOf I).matrix.map KMeansLP.QueryInput.rowEncoding).flatten) := by
    rw [bodyWord, hm, encode_pairWord, restWord_pairWord, restWord_pairWord]
  have hl : (KMeansLP.QueryInput.mask G).length = (KMeansLP.QueryInput.mask I.clients).length := by
    rw [KMeansLP.QueryInput.mask_length, KMeansLP.QueryInput.mask_length]
  have hl' : (KMeansLP.QueryInput.mask G).length =
      (KMeansLP.QueryInput.mask I.facilities).length := by
    rw [KMeansLP.QueryInput.mask_length, KMeansLP.QueryInput.mask_length]
  refine ⟨?_, ?_, ?_, hr⟩
  · rw [budgetWord, hm, encode_pairWord, restWord_pairWord, firstWord_pairWord]
  · rw [clientWord, hr, hb, takeWord, restWord_pairWord, firstWord_pairWord, hl]
    exact List.take_left' rfl
  · rw [facilityWord, hr, hb, dropWord, restWord_pairWord, firstWord_pairWord, hl,
      List.drop_left' rfl, takeWord, restWord_pairWord, firstWord_pairWord, hl']
    exact List.take_left' rfl

/-- **The hard test on the query code** decides `HardRestriction`, for any decision procedure. -/
theorem hardWord_code (I : MetricInput) (G : Finset (Fin I.n))
    [Decidable (HardRestriction I.clients I.facilities I.k G)] :
    hardWord (queryCode I G) = decide (HardRestriction I.clients I.facilities I.k G) := by
  obtain ⟨hk, hc, hf, hr⟩ := readers_code I G
  rw [hardWord, hk, hc, hf, hr, bitsValue_encodeNat]
  exact hardMask_tableOf I G

/-- **The empty answer on the query code** is the mask of the empty set. -/
theorem easyWord_code (I : MetricInput) (G : Finset (Fin I.n)) :
    easyWord (queryCode I G) = KMeansHistory.mask (∅ : Finset (Fin I.n)) := by
  rw [easyWord, (readers_code I G).2.2.2, KMeansLP.QueryInput.mask_length]
  exact emptyMask_eq I.n

#print axioms queryFrame_eq
#print axioms bitsValue_encodePosNum
#print axioms bitsValue_encodeNat
#print axioms encode_pairWord
#print axioms hardWord_code
#print axioms easyWord_code

end KMeansRuntime.Hard
