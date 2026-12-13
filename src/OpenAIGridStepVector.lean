import OpenAIGridScoreExact
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective

abbrev StepInput := List ℚ × List ℚ × PlanCode × ℕ × ℕ

def trialVector (x : List ℚ) (i j : ℕ) (t : ℚ) : List ℚ :=
  (List.range x.length).map fun k =>
    atRat x k + t * (if decide (k = i) then 1 else if decide (k = j) then -1 else 0)

def smallerQ (a b : ℚ) := if decide (a ≤ b) then a else b

def endpoints (single : Bool) (v : StepInput) :=
  let u := v.1
  let x := v.2.1
  let i := v.2.2.2.1
  let j := if single then i else v.2.2.2.2
  let a := atRat x i
  let b := atRat u i - a
  let l := if single then -a else -smallerQ a (atRat u j - atRat x j)
  let r := if single then b else smallerQ b (atRat x j)
  (trialVector x i j l,trialVector x i j r)

def prefer (v : List ℚ × PlanCode × List ℚ × List ℚ) :=
  if decide (score v.1 v.2.2.1 v.2.1 ≤ score v.1 v.2.2.2 v.2.1) then v.2.2.1 else v.2.2.2

def stepVector (single : Bool) (v : StepInput) := prefer (v.1,v.2.2.1,endpoints single v)

@[fun_prop] theorem trialVector_poly :
    Poly (fun v : List ℚ × ℕ × ℕ × ℚ => trialVector v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  unfold trialVector
  apply Poly.list_map
  · unfold atRat; fun_prop
  · exact Poly.comp Poly.list_indices (g:=fun v : List ℚ × ℕ × ℕ × ℚ => v.1) Poly.fst

@[fun_prop] theorem endpoints_poly (single : Bool) : Poly (endpoints single) := by
  have make (i j : StepInput → ℕ) (t : StepInput → ℚ) (hi : Poly i) (hj : Poly j) (ht : Poly t) :
      Poly (fun v : StepInput => trialVector v.2.1 (i v) (j v) (t v)) :=
    Poly.comp trialVector_poly (Poly.pair (by fun_prop) (Poly.pair hi (Poly.pair hj ht)))
  unfold endpoints smallerQ atRat
  apply Poly.pair <;> apply make <;> fun_prop

@[fun_prop] theorem prefer_poly : Poly prefer := by
  have a := Poly.comp score_poly (g:=fun v : List ℚ × PlanCode × List ℚ × List ℚ => (v.1,v.2.2.1,v.2.1)) (by fun_prop)
  have b := Poly.comp score_poly (g:=fun v : List ℚ × PlanCode × List ℚ × List ℚ => (v.1,v.2.2.2,v.2.1)) (by fun_prop)
  unfold prefer
  apply Poly.ite <;> fun_prop (disch := assumption)

@[fun_prop] theorem stepVector_poly (single : Bool) : Poly (stepVector single) :=
  Poly.comp prefer_poly (g:=fun v : StepInput => (v.1,v.2.2.1,endpoints single v))
    (Poly.pair Poly.fst (Poly.pair (by fun_prop) (endpoints_poly single)))

#print axioms stepVector_poly
end
end KMeansLP.GridEncoding
