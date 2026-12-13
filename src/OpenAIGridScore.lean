import OpenAIGridNormalizeExact
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective

def affineRow (x : List ℚ) (t : ChordCode) :=
  (t.2.2.2.map fun p => p.2 * atRat x p.1).sum

def errorRow (u x : List ℚ) (t : ChordCode) :=
  (t.2.2.2.map fun p => p.2*p.2 * atRat x p.1 * (atRat u p.1 - atRat x p.1)).sum

def score (u x : List ℚ) (j : PlanCode) : ℚ :=
  j.1 + (j.2.1.map (fun l => l.2.2 * atRat x l.2.1)).sum +
    (j.2.2.map (fun t => t.2.1 * ((t.2.2.1 + affineRow x t)*(t.2.2.1 + affineRow x t)))).sum +
    (j.2.2.map (fun t => t.2.1 * errorRow u x t)).sum

@[fun_prop] theorem affineRow_poly : Poly (fun v : List ℚ × ChordCode => affineRow v.1 v.2) := by
  unfold affineRow
  apply Poly.comp Poly.rat_sum
  apply Poly.list_map
  · unfold atRat; fun_prop
  · fun_prop

@[fun_prop] theorem errorRow_poly :
    Poly (fun v : List ℚ × List ℚ × ChordCode => errorRow v.1 v.2.1 v.2.2) := by
  unfold errorRow
  apply Poly.comp Poly.rat_sum
  apply Poly.list_map
  · unfold atRat; fun_prop
  · fun_prop

abbrev ScoreInput := List ℚ × List ℚ × PlanCode
@[fun_prop] theorem score_poly : Poly (fun v : ScoreInput => score v.1 v.2.1 v.2.2) := by
  have lin : Poly (fun v : ScoreInput => (v.2.2.2.1.map fun l => l.2.2 * atRat v.2.1 l.2.1).sum) := by
    apply Poly.comp Poly.rat_sum
    apply Poly.list_map
    · unfold atRat; fun_prop
    · fun_prop
  have sq : Poly (fun v : ScoreInput => (v.2.2.2.2.map (fun t =>
      t.2.1 * ((t.2.2.1 + affineRow v.2.1 t)*(t.2.2.1 + affineRow v.2.1 t)))).sum) := by
    have a := Poly.comp affineRow_poly (g:=fun v : ScoreInput × ChordCode => (v.1.2.1,v.2)) (by fun_prop)
    apply Poly.comp Poly.rat_sum
    apply Poly.list_map <;> fun_prop (disch := assumption)
  have noise : Poly (fun v : ScoreInput =>
      (v.2.2.2.2.map fun t => t.2.1 * errorRow v.1 v.2.1 t).sum) := by
    have e := Poly.comp errorRow_poly (g:=fun v : ScoreInput × ChordCode => (v.1.1,v.1.2.1,v.2)) (by fun_prop)
    apply Poly.comp Poly.rat_sum
    apply Poly.list_map <;> fun_prop (disch := assumption)
  unfold score
  fun_prop (disch := assumption)

#print axioms score_poly
end
end KMeansLP.GridEncoding
