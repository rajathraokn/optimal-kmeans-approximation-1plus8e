import OpenAIGridRawData
import OpenAIGridOrderedPoints
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective

abbrev Scales := List ℚ × List ℚ
abbrev ChordCode := MarkCode × ℚ × ℚ × List (ℕ × ℚ)
abbrev PlanCode := ℚ × List LinCode × List ChordCode

def scales (rows : List StartRow) : Scales :=
  (rows.map (fun r => (⌊r.1⌋₊:ℚ)),rows.map fun r => if decide (r.2.1 < 0) then -r.2.1 else 1)

def normalizedSquare (s : Scales) (t : MassCode) : ChordCode :=
  let g := t.2.2.1
  let v := t.2.2.2.1
  let w := t.2.2.2.2
  (t.1,w,g*(t.2.1.map (atRat s.1)).sum-v,t.2.1.map (fun i => (i,g/atRat s.2 i)))

def normalizeRaw (s : Scales) (j : RawCode) : PlanCode :=
  (j.1+(j.2.1.map (fun t => t.2.2*atRat s.1 t.2.1)).sum,
    j.2.1.map (fun t => (t.1,t.2.1,t.2.2/atRat s.2 t.2.1)),
    j.2.2.map (normalizedSquare s))

@[fun_prop] theorem scales_poly : Poly scales := by
  unfold scales
  apply Poly.pair <;> apply Poly.list_map <;> fun_prop

@[fun_prop] theorem normalizedSquare_poly :
    Poly (fun v : Scales × MassCode => normalizedSquare v.1 v.2) := by
  unfold normalizedSquare atRat
  apply Poly.pair (by fun_prop)
  apply Poly.pair (by fun_prop)
  apply Poly.pair
  · have hs : Poly (fun v : Scales × MassCode => (v.2.2.1.map (atRat v.1.1)).sum) := by
      apply Poly.comp Poly.rat_sum
      apply Poly.list_map
      · unfold atRat; fun_prop
      · fun_prop
    fun_prop (disch := assumption)
  · apply Poly.list_map <;> fun_prop

@[fun_prop] theorem normalizeRaw_poly :
    Poly (fun v : Scales × RawCode => normalizeRaw v.1 v.2) := by
  unfold normalizeRaw
  apply Poly.pair
  · have hs : Poly (fun v : Scales × RawCode =>
        (v.2.2.1.map (fun t => t.2.2*atRat v.1.1 t.2.1)).sum) := by
      apply Poly.comp Poly.rat_sum
      apply Poly.list_map
      · unfold atRat; fun_prop
      · fun_prop
    fun_prop (disch := assumption)
  · apply Poly.pair
    · apply Poly.list_map
      · unfold atRat; fun_prop
      · fun_prop
    · apply Poly.list_map
      · exact Poly.comp normalizedSquare_poly (g:=fun v : (Scales × RawCode) × MassCode => (v.1.1,v.2)) (by fun_prop)
      · fun_prop

#print axioms normalizeRaw_poly
#print axioms scales_poly
end
end KMeansLP.GridEncoding
