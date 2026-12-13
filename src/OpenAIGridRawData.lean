import OpenAIGridObjectiveConstants
import OpenAIGridSquareParameters
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

abbrev MarkCode := Bool × ℕ
abbrev LinCode := MarkCode × ℕ × ℚ
abbrev MassCode := MarkCode × List ℕ × SquareParams
abbrev RawCode := ℚ × List LinCode × List MassCode

def tag {n : ℕ} : Option (Fin n) → MarkCode
  | none => (true,0)
  | some i => (false,i.val)

def rawCode {α : Type} [LinearOrder α] {n : ℕ} (E : Finset α) (J : RawObjective α (Fin n)) : RawCode :=
  (J.fixed,J.linear.map (fun t => (tag t.mark,E.sort.idxOf t.item.1,t.item.2)),
    J.squares.map (fun t => (tag t.mark,t.support.sort.map (fun a => E.sort.idxOf a),numbers t)))

def addRaw (a b : RawCode) : RawCode := (a.1+b.1,a.2.1++b.2.1,a.2.2++b.2.2)

def scaleRaw (k : ℚ) (a : RawCode) : RawCode :=
  (k*a.1,a.2.1.map (fun l => (l.1,l.2.1,k*l.2.2)),
    a.2.2.map (fun t => (t.1,t.2.1,t.2.2.1,t.2.2.2.1,k*t.2.2.2.2)))

def sumRaw (xs : List RawCode) : RawCode :=
  ((xs.map Prod.fst).sum,xs.flatMap (fun x => x.2.1),xs.flatMap (fun x => x.2.2))

@[fun_prop] theorem addRaw_poly : Poly (fun v : RawCode × RawCode => addRaw v.1 v.2) := by
  unfold addRaw; fun_prop

@[fun_prop] theorem scaleRaw_poly : Poly (fun v : ℚ × RawCode => scaleRaw v.1 v.2) := by
  unfold scaleRaw
  apply Poly.pair
  · fun_prop
  apply Poly.pair <;> apply Poly.list_map <;> fun_prop

@[fun_prop] theorem sumRaw_poly : Poly sumRaw := by
  unfold sumRaw
  apply Poly.pair
  · apply Poly.comp Poly.rat_sum
    apply Poly.list_map <;> fun_prop
  apply Poly.pair <;> apply Poly.list_flatMap <;> fun_prop

variable {α : Type} [LinearOrder α] {n : ℕ}

theorem addRaw_exact (E : Finset α) (J K : RawObjective α (Fin n)) :
    addRaw (rawCode E J) (rawCode E K) = rawCode E (claudeAdd J K) := by
  simp only [addRaw,rawCode,claudeAdd,List.map_append]

theorem scaleRaw_exact (E : Finset α) (k : ℚ) (J : RawObjective α (Fin n)) :
    scaleRaw k (rawCode E J) = rawCode E (claudeScale k J) := by
  simp only [scaleRaw,rawCode,claudeScale,List.map_map,Function.comp_def,numbers]

theorem sumRaw_exact {β : Type} (E : Finset α) (l : List β) (J : β → RawObjective α (Fin n)) :
    sumRaw (l.map (fun j => rawCode E (J j))) = rawCode E (claudeSum l J) := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    change addRaw (rawCode E (J a)) (sumRaw (xs.map (fun j => rawCode E (J j)))) =
      rawCode E (claudeAdd (J a) (claudeSum xs J))
    rw [ih,addRaw_exact]

def siteTag (z : GeometryData) (s : ℕ) : MarkCode := (false,z.1.1.1.1[s]?.getD 0)

@[fun_prop] theorem siteTag_poly : Poly (fun v : GeometryData × ℕ => siteTag v.1 v.2) := by
  unfold siteTag; fun_prop

theorem siteTag_exact (x : Instance) (h M : ℚ) (s : Fin x.I.clients.card) :
    siteTag (encodedGeometry x h M) s = tag (some (enum x.I.clients s : Fin x.I.n)) := by
  simp only [siteTag,encodedGeometry,Instance.view,siteIds,map_enum,List.getElem?_ofFn,dite_eq_left s.isLt,
    Option.getD_some,tag]

#print axioms sumRaw_exact
#print axioms sumRaw_poly
end
end KMeansLP.GridEncoding
