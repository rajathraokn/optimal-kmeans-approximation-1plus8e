import OpenAIGridStepVector
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective

variable {α : Type} [LinearOrder α]

theorem sorted_positions (E : Finset α) :
    List.range E.sort.length = E.sort.map (fun k => E.sort.idxOf k) := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    rw [List.getElem_range,List.getElem_map]
    exact ((E.sort_nodup _).idxOf_getElem i (by simpa using hi)).symm

theorem same_position (E : Finset α) (i j : α) (hi : i ∈ E) (hj : j ∈ E) :
    E.sort.idxOf i = E.sort.idxOf j ↔ i = j := by
  constructor
  · intro h
    have r := readAt E (fun k => if k=i then 1 else 0) i hi
    rw [h,readAt E _ _ hj,ite_eq_left rfl] at r
    by_contra hn
    simp [Ne.symm hn] at r
  · exact fun h => h ▸ rfl

theorem trialVector_exact (E : Finset α) (x : Point α) (i j : α) (hi : i ∈ E) (hj : j ∈ E) (t : ℚ) :
    trialVector (E.sort.map x) (E.sort.idxOf i) (E.sort.idxOf j) t =
      E.sort.map (shift x (dir i j) t) := by
  rw [trialVector,List.length_map,sorted_positions,List.map_map]
  apply List.map_congr_left
  intro k hk
  have mem := (Finset.mem_sort _).mp hk
  simp only [Function.comp_def,decide_eq_true_eq,same_position E k i mem hi,
    same_position E k j mem hj,readAt E x k mem,shift,dir]

theorem trialAxis_exact (E : Finset α) (x : Point α) (i : α) (hi : i ∈ E) (t : ℚ) :
    trialVector (E.sort.map x) (E.sort.idxOf i) (E.sort.idxOf i) t =
      E.sort.map (shift x (axis i) t) := by
  rw [trialVector_exact E x i i hi hi t]
  have h : dir i i = axis i := by
    funext k
    by_cases h : k=i <;> simp [dir,axis,h]
  rw [h]

def evaluates (E : Finset α) (u : Point α) (p : PlanCode) (P : Quadratic α) :=
  ∀ y, score (E.sort.map u) (E.sort.map y) p = P.eval y

theorem prefer_exact (E : Finset α) (u : Point α) (p : PlanCode) (P : Quadratic α)
    (ok : evaluates E u p P) (x d : Point α) (l r : ℚ) :
    prefer (E.sort.map u,p,E.sort.map (shift x d l),E.sort.map (shift x d r)) =
      E.sort.map (better P x d l r) := by
  simp only [prefer,ok _,decide_eq_true_eq,better]
  split <;> rfl

theorem smallerQ_eq (a b : ℚ) : smallerQ a b = min a b := by
  simp [smallerQ,min_def]

theorem pairMove_exact (E : Finset α) (u x : Point α) (p : PlanCode) (P : Quadratic α)
    (ok : evaluates E u p P) (i j : α) (hi : i ∈ E) (hj : j ∈ E) :
    stepVector false (E.sort.map u,E.sort.map x,p,E.sort.idxOf i,E.sort.idxOf j) =
      E.sort.map (pairMove P u x i j) := by
  simp only [stepVector,endpoints,Bool.false_eq_true,ite_false,smallerQ_eq,readAt E x i hi,
    readAt E u i hi,readAt E x j hj,readAt E u j hj,trialVector_exact E x i j hi hj]
  exact prefer_exact E u p P ok x (dir i j) (left u x i j) (right u x i j)

theorem axisMove_exact (E : Finset α) (u x : Point α) (p : PlanCode) (P : Quadratic α)
    (ok : evaluates E u p P) (i : α) (hi : i ∈ E) (j : ℕ) :
    stepVector true (E.sort.map u,E.sort.map x,p,E.sort.idxOf i,j) =
      E.sort.map (better P x (axis i) (-x i) (u i-x i)) := by
  simp only [stepVector,endpoints,ite_true,readAt E x i hi,readAt E u i hi,trialAxis_exact E x i hi]
  exact prefer_exact E u p P ok x (axis i) _ _

#print axioms pairMove_exact
#print axioms axisMove_exact
end
end KMeansLP.GridEncoding
