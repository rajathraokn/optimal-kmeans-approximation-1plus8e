import OpenAIRoundInputSize
import OpenAIGeneratedSeed
import ClaudeQueryWord
import ClaudeParallelRoundingTable

namespace KMeansPhysicalCopies.GraphFromState
open KMeansHistory KMeansBudget KMeansLP KMeansRounding RoundingTable OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

private theorem ratio_length (q : ℚ) : (enc q).length ≤ (ratWord q).length + 4 := by
  change (encodePair Signed.encode Nat.bits (q.num,q.den)).length ≤ _
  simp only [encodePair_length, Signed.encode, Signed.parts, encodeBool, List.length_cons, List.length_nil,
    ratWord, List.length_append, frame_length, QueryInput.encodeNat_eq_bits]
  omega

def scalarScale (A : RandomAccuracy ε) : ℕ :=
  let d : ℕ := 2^A.plan.exponent
  d + (enc d).length + (enc (1/(d:ℚ))).length + scheduleWidth A.plan.schedule + 12

def blockPolynomial (A : RandomAccuracy ε) : Polynomial ℕ :=
  let d : ℕ := 2^A.plan.exponent
  let b := A.plan.schedule.threshold A.plan.error
  (budget d b.num.toNat b.den).comp (Polynomial.C 100*((Polynomial.X+1)*Polynomial.C (scalarScale A)+1)^3)

def roundInput (I : MetricInput) (A : RandomAccuracy ε) (D : I.BudgetedGrids A.plan)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)
    (r : ℕ) (u : KMeansPhysicalCopies.State (Fin (D.count G)) (Fin I.n) (2^A.plan.exponent)) :
    PhysicalInput (2^A.plan.exponent) :=
  letI : MetricSpace (Fin I.n) := I.space
  ⟨D.count G,I.n,u,(D.build G hg).run.geometry I.d (fun _ _ => rfl),A.plan.schedule.clock r⟩

/-- A single polynomial in the raw input length bounds every generated round
of every restriction, irrespective of its state or LP denominators. -/
theorem round_width (I : MetricInput) (A : RandomAccuracy ε) (D : I.BudgetedGrids A.plan)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)
    (r : ℕ) (hr : r < A.plan.schedule.rounds)
    (u : KMeansPhysicalCopies.State (Fin (D.count G)) (Fin I.n) (2^A.plan.exponent))
    (hb : 0 ≤ A.plan.schedule.threshold A.plan.error) :
    let x := roundInput I A D G hg r u
    let b := A.plan.schedule.threshold A.plan.error
    Nat.log2 (ticketDen (x.physicalStep b))+1 ≤ (blockPolynomial A).eval I.encode.length := by
  let : MetricSpace (Fin I.n) := I.space
  let d : ℕ := 2^A.plan.exponent
  let x := roundInput I A D G hg r u
  let b := A.plan.schedule.threshold A.plan.error
  let N := I.encode.length
  let t := scalarScale A
  let L := (N+1)*t
  have summands (a b c s : ℕ) : let T := a+b+c+s+12
      a ≤ T ∧ b ≤ T ∧ c ≤ T ∧ s+4 ≤ T := by intro T; dsimp [T]; omega
  obtain ⟨td,tdw,tgw,ts⟩ := summands d (enc d).length (enc (1/(d:ℚ))).length (scheduleWidth A.plan.schedule)
  change d ≤ t at td
  change (enc d).length ≤ t at tdw
  change (enc (1/(d:ℚ))).length ≤ t at tgw
  change scheduleWidth A.plan.schedule + 4 ≤ t at ts
  have t12 : 12 ≤ t := Nat.le_add_left _ _
  have grow : N*d + t ≤ L := by
    change N*d + t ≤ (N+1)*t
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left N td) _
  have small : N + t ≤ L := by
    change N + t ≤ (N+1)*t
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left N (show 1≤t by omega)) _
  have hk : I.k ≤ N := I.capacity.trans ((show I.facilities.card ≤ I.n by simpa using Finset.card_le_univ I.facilities).trans I.dimension_length)
  obtain ⟨wτ,wp,wφ,-⟩ := scheduleWidth_spec A.plan.schedule r hr
  have hm : x.m ≤ L := (D.bound G).trans ((Nat.add_le_add_right (Nat.mul_le_mul_right d hk) 4).trans ((Nat.add_le_add_left (show 4 ≤ t by omega) _).trans grow))
  have hs : ∀ i j, (enc (x.geom.d i j)).length ≤ L := by
    intro i j
    let U := (D.build G hg).run
    have H := I.cell_width (U.site i) (U.site j)
    exact (ratio_length _).trans (show (ratWord (I.d (U.site i) (U.site j))).length + 4 ≤ L by exact (Nat.add_le_add H (show 4 ≤ t by omega)).trans small)
  have size := x.length_bound L hm (I.dimension_length.trans ((Nat.le_add_right N t).trans small)) (td.trans ((Nat.le_add_left t N).trans small))
    (tdw.trans ((Nat.le_add_left t N).trans small)) hs (tgw.trans ((Nat.le_add_left t N).trans small))
    ((ratio_length _).trans (show (ratWord (A.plan.schedule.clock r).τ).length + 4 ≤ L by exact (Nat.add_le_add_right wτ 4).trans (ts.trans ((Nat.le_add_left t N).trans small))))
    ((ratio_length _).trans (show (ratWord (A.plan.schedule.clock r).p).length + 4 ≤ L by exact (Nat.add_le_add_right wp 4).trans (ts.trans ((Nat.le_add_left t N).trans small))))
    ((ratio_length _).trans (show (ratWord (A.plan.schedule.clock r).φ).length + 4 ≤ L by exact (Nat.add_le_add_right wφ 4).trans (ts.trans ((Nat.le_add_left t N).trans small))))
  change Nat.log2 (ticketDen (x.physicalStep b))+1 ≤ _
  rw [←x.physical_width b hb]
  have hw := x.request.val.width_bound d b.num.toNat b.den
  have poly := polynomial_eval_mono (budget d b.num.toNat b.den) size
  apply hw.trans
  change (budget d b.num.toNat b.den).eval (encodeRequest x.request).length ≤ (blockPolynomial A).eval N
  rw [show (blockPolynomial A).eval N = (budget d b.num.toNat b.den).eval (100*(L+1)^3) by
    simp only [blockPolynomial,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_C,L,t,d,b]]
  exact poly

#print axioms round_width
end
end KMeansPhysicalCopies.GraphFromState
