import OpenAIGridActivationRows
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective KMeansGridPrecision

theorem settled_off {ι : Type} [LinearOrder ι] {n} (E : Finset (Id ι (Fin n))) (S : Finset (Fin n))
    (units : Fin n → Finset ι) (o : ι → Option (Fin n)) (q : Point (Id ι (Fin n)))
    (c : ℚ) (l : List (Marked (Fin n) (Id ι (Fin n) × ℚ))) (ts : List (Marked (Fin n) (Term (Id ι (Fin n)))))
    (e : Id ι (Fin n)) (s : Fin n) (hs : s ∉ targets S units o e) :
    (settledTable E S units o q c l ts).activation e s = 0 := by
  have special (a : Id ι (Fin n) → ℕ) (i : Id ι (Fin n)) (m : ℕ)
      (W : Finset (Fin (targets S units o i).card)) (b : Bool) :
      (specialTable (targets S units o) a i m (labelledWindow (targets S units o i) W) b).activation e s = 0 := by
    by_cases h : e=i
    · subst i
      have hw : s ∉ labelledWindow (targets S units o e) W :=
        fun z => hs (labelledWindow_subset _ _ z)
      simp [specialTable,issued,hs,hw]
    · simp [specialTable,h,issued,hs]
  unfold settledTable
  dsimp only
  split
  · split
    · exact special _ _ _ _ _
    · simp [integralTable,issued,hs]
  · simp [integralTable,issued,hs]

theorem stageColumns_exact (x : Instance) {Δ : ℕ} {h : ℚ} (P : Parameters Δ h) :
    let B := x.setup h P.M P.δ
    let E := coordinates B.facilities B.reps B.owner
    let z := encodedGeometry x h P.M
    activationRows z (stageCounts P z) = columnCounts x E (trueCounts x P).activation := by
  let B := x.setup h P.M P.δ
  let E := coordinates B.facilities B.reps B.owner
  let q := fun i => (Δ:ℚ)*wt B.unit B.owner (fun p => heft p.2) P.γ i
  let β := weight (signed B.reps B.unit B.owner)
  let J := actualRaw x h P.M P.δ P.γ P.T (1/(Δ:ℚ)) P.ν
  dsimp only
  rw [stageCounts_exact]
  apply rows_exact
  intro i _ s hs
  exact settled_off E B.reps B.unit B.owner q (J.offset q) (J.slopes β) (J.terms β q) i s hs

#print axioms stageColumns_exact
end
end KMeansLP.GridEncoding
