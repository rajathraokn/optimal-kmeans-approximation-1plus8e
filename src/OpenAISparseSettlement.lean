import OpenAIFrozenSettlement
import FrozenStageA
namespace KMeansSpecialStar.BinarySettlement
open KMeansFrozenStageA KMeansChordObjective KMeansLinkedGrid
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

abbrev SelectData := Bool × ℕ
abbrev LinearData := SelectData × ℕ × ℚ
abbrev SquareData := SelectData × (ℚ × ℚ) × List (ℕ × ℚ)
abbrev PointData := ℕ × ℚ × List ℚ
abbrev ObjectiveData := (List ℕ × ℚ) × (ℚ × PointData) × (List LinearData × List SquareData)

def selectorData {n} : Choice n → SelectData
  | .nominal => (true,0)
  | .target t => (false,t.val)

def readValue (xs : List ℚ) (i : ℕ) := xs[i]?.getD 0

def freezeLin (p : PointData) (l : LinearData) : AtomData :=
  if l.2.1=p.1 then (l.1,0,l.2.2*p.2.1,0) else (l.1,l.2.2*readValue p.2.2 l.2.1,0,0)

def coefficient (key : ℕ) (rows : List (ℕ × ℚ)) : ℚ :=
  (((rows.filter (fun t => decide (t.1=key))).map Prod.snd).head?).getD 0

def dot (xs : List ℚ) (rows : List (ℕ × ℚ)) := (rows.map (fun t => t.2*readValue xs t.1)).sum

def freezeSq (p : PointData) (s : SquareData) : AtomData :=
  let a := coefficient p.1 s.2.2
  let b := s.2.1.2 + dot p.2.2 s.2.2 - a*readValue p.2.2 p.1
  let m := a*p.2.1
  let w := s.2.1.1
  (s.1,w*(b*b),2*w*b*m,w*(m*m))

@[fun_prop] theorem freezeLin_poly : Poly (fun t : PointData × LinearData => freezeLin t.1 t.2) := by
  unfold freezeLin readValue
  fun_prop

@[fun_prop] theorem coeff_poly : Poly (fun z : ℕ × List (ℕ × ℚ) => coefficient z.1 z.2) := by
  unfold coefficient
  apply Poly.list_head_comp
  apply Poly.list_map
  · fun_prop
  · apply Poly.list_filter <;> fun_prop

@[fun_prop] theorem dot_poly : Poly (fun z : List ℚ × List (ℕ × ℚ) => dot z.1 z.2) := by
  unfold dot
  apply Poly.comp Poly.rat_sum
  apply Poly.list_map
  · unfold readValue; fun_prop
  · fun_prop

@[fun_prop] theorem freezeSq_poly : Poly (fun t : PointData × SquareData => freezeSq t.1 t.2) := by
  unfold freezeSq readValue
  have hc : Poly (fun t : PointData × SquareData => coefficient t.1.1 t.2.2.2) := Poly.comp coeff_poly (g := fun w : PointData × SquareData => (w.1.1,w.2.2.2)) (by fun_prop)
  have hd : Poly (fun t : PointData × SquareData => dot t.1.2.2 t.2.2.2) := Poly.comp dot_poly (g := fun w : PointData × SquareData => (w.1.2.2,w.2.2.2)) (by fun_prop)
  fun_prop (disch := assumption)

def freezeLists (p : PointData) (ls : List LinearData) (ss : List SquareData) :=
  ls.map (freezeLin p) ++ ss.map (freezeSq p)

def sparseOut (z : ObjectiveData) := frozenOut (z.1,z.2.1.1,freezeLists z.2.1.2 z.2.2.1 z.2.2.2)

@[fun_prop] theorem sparse_poly : Poly sparseOut := by
  unfold sparseOut
  apply Poly.comp frozen_poly
  apply Poly.pair
  · fun_prop
  · apply Poly.pair
    · fun_prop
    · unfold freezeLists
      apply Poly.comp Poly.list_append (g := fun a : ObjectiveData =>
        (List.map (freezeLin a.2.1.2) a.2.2.1,List.map (freezeSq a.2.1.2) a.2.2.2))
      apply Poly.pair
      · apply Poly.list_map
        · exact Poly.comp freezeLin_poly (g := fun a : ObjectiveData × LinearData => (a.1.2.1.2,a.2)) (by fun_prop)
        · fun_prop
      · apply Poly.list_map
        · exact Poly.comp freezeSq_poly (g := fun a : ObjectiveData × SquareData => (a.1.2.1.2,a.2)) (by fun_prop)
        · fun_prop

end
end KMeansSpecialStar.BinarySettlement
