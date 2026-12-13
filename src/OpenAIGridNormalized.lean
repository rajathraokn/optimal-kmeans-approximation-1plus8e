import OpenAIGridSignedRun
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective KMeansGridPrecision

theorem normalized_exact {α : Type} [LinearOrder α] {n} (E : Finset α)
    (J : RawObjective α (Fin n)) (s q : Point α) (ok : supported E J) :
    let β := weight s
    let u := width β q
    let x := KMeansStageA.start β q
    let c := J.offset q
    let l := J.slopes β
    let ts := J.terms β q
    roundStage (E.sort.map (fun i => (q i,s i,u i,x i)),planCode E c l ts) =
      E.sort.map (normalizedPlan E s q (markedBase c l) (ts.map Marked.item)) := by
  dsimp only
  exact roundStage_exact E s _ _ _ _ (fun y => score_raw E J (weight s) q _ y ok) q

end
end KMeansLP.GridEncoding
