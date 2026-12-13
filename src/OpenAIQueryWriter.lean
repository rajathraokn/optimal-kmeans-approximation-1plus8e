import OpenAIBoxMachine
import OpenRandomQueryWordlistWriter

namespace KMeansLP

open OAI.MetricKMedianRecovery
open OAI.MetricKMedianRecovery.BitMachine

theorem writePairBits_output (w t : List Bool) :
    (writePairBits w t).1 = pairBits (w,t) :=
  (random_query_pair_writer w t).1

theorem writeQueryFields_output (ws : List (List Bool)) :
    (writeQueryFields ws).1 = WordList.encode ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change true :: (writePairBits w (writeQueryFields ws).1).1 =
      true :: pairBits (w, WordList.encode ws)
    rw [writePairBits_output,ih]

/-- Assemble the four already-encoded fields consumed by the bounded LP decision machine. -/
def assembleBoxWord (n m bound rows : List Bool) : List Bool :=
  (writePairBits n (writePairBits m (writePairBits bound rows).1).1).1

theorem assembleBoxWord_eq (q : KMeansBoxQuery.Question) :
    assembleBoxWord (List.replicate q.cols true) (List.replicate q.rows true) q.bound.bits
      (BinaryRow.rowsEncode (List.ofFn (fun r => Ellipsoid.integerRow (q.coeff r) (q.rhs r)))) =
    KMeansBoxQuery.encoding q := by
  simp only [assembleBoxWord, writePairBits_output]
  rfl

/-- Compose four encoded-field machines with the native bit-machine pair constructor. -/
noncomputable def assembleBoxWord_computes {n m b rs : List Bool → List Bool}
    (hn : PolyComputes n) (hm : PolyComputes m) (hb : PolyComputes b) (hr : PolyComputes rs) :
    PolyComputes (fun x => assembleBoxWord (n x) (m x) (b x) (rs x)) := by
  simp only [assembleBoxWord, writePairBits_output]
  exact hn.pair (hm.pair (hb.pair hr))

#print axioms writeQueryFields_output
#print axioms assembleBoxWord_eq
#print axioms assembleBoxWord_computes
end KMeansLP
