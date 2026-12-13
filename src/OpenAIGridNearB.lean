import OpenAIGridOffers
import OpenAIGridModelCode
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansStageB KMeansLinkedGrid

abbrev NearInput := List Bool × List Bool × List ℚ × List ℕ × List ℚ × ℚ

def offersB (g : ℚ) (v : NearInput) :=
  ((v.1.zip v.2.1).zip (v.2.2.1.zip v.2.2.2.1)).map fun r =>
    if r.1.1 then (if r.1.2 then g*(r.2.2:ℚ) else g*(⌊r.2.1⌋₊:ℚ)) else 0

def nearB (g ν : ℚ) (v : NearInput) : PlanCode :=
  let ids := selectedIndices (splitMask false (v.1,v.2.1))
  (0,priced g (true,0) ids v.2.2.2.2.1,
    [((true,0),v.2.2.2.2.2/(4*ν),1-(offersB g v).sum,ids.map fun i => (i,-g))])

def farB (g : ℚ) (v : List Bool × List ℚ) : PlanCode :=
  (0,priced g (true,0) (selectedIndices v.1) v.2,[])

@[fun_prop] theorem offersB_poly (g : ℚ) : Poly (offersB g) := by
  unfold offersB
  apply Poly.list_map <;> fun_prop

@[fun_prop] theorem nearB_poly (g ν : ℚ) : Poly (nearB g ν) := by
  have ids := Poly.comp selectedIndices_poly (Poly.comp (splitMask_poly false)
    (g:=fun v : NearInput => (v.1,v.2.1)) (by fun_prop))
  have lin := Poly.comp (priced_poly g) (g:=fun v : NearInput =>
    ((true,0),selectedIndices (splitMask false (v.1,v.2.1)),v.2.2.2.2.1))
    (Poly.pair (by fun_prop) (Poly.pair ids (by fun_prop)))
  have co : Poly (fun v : NearInput => (selectedIndices (splitMask false (v.1,v.2.1))).map fun i => (i,-g)) := by
    apply Poly.list_map
    · fun_prop
    · exact ids
  have sm := Poly.comp Poly.rat_sum (offersB_poly g)
  unfold nearB
  apply Poly.pair (by fun_prop)
  apply Poly.pair lin
  fun_prop (disch := assumption)

@[fun_prop] theorem farB_poly (g : ℚ) : Poly (farB g) := by
  have lin := Poly.comp (priced_poly g) (g:=fun v : List Bool × List ℚ =>
    ((true,0),selectedIndices v.1,v.2)) (by fun_prop)
  unfold farB
  exact Poly.pair (by fun_prop) (Poly.pair lin (by fun_prop))

variable {α κ : Type} [LinearOrder α] [DecidableEq κ]

def nearInput (F A : Finset α) (free : α → Bool) (q : Point α) (m : α → ℕ) (price : Point α) (L : ℚ) : NearInput :=
  (F.sort.map (fun i => decide (i ∈ A)),F.sort.map free,F.sort.map q,
    F.sort.map (fun i => if free i then m i else 0),F.sort.map price,L)

theorem offersB_exact (F A : Finset α) (free : α → Bool) (q : Point α) (m : α → ℕ) (price : Point α) (L g : ℚ) :
    let T := A.filter (fun i => free i ≠ true)
    let v := fun i => if i ∈ A ∧ free i = true then g*(m i:ℚ) else 0
    (offersB g (nearInput F A free q m price L)).sum = ∑ i ∈ F, baseOffer g q T v i := by
  dsimp only [offersB,nearInput]
  rw [alignRows,alignRows,alignRows,List.map_map,←sorted_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : i ∈ A <;> cases hf : free i <;> simp [baseOffer,h,hf]

theorem nearB_exact (F A H : Finset α) (free : α → Bool) (q : Point α) (m : α → ℕ)
    (price : Point α) (L g ν : ℚ) :
    let T := A.filter (fun i => free i ≠ true)
    let v := fun i => if i ∈ A ∧ free i = true then g*(m i:ℚ) else 0
    nearB g ν (nearInput F A free q m price L) =
      modelCode F (model F g q price (.near H T v L ν : KMeansStageB.Plan α Unit)) := by
  let T := A.filter (fun i => free i ≠ true)
  let R := F.filter (· ∈ T)
  have ix : selectedIndices (splitMask false ((F.sort.map (fun i => decide (i ∈ A))),F.sort.map free)) =
      R.sort.map (fun i => F.sort.idxOf i) := by
    rw [splitMask,alignRows,List.map_map,selectedIndices_exact _ (Finset.sort_nodup _ _)]
    unfold R
    rw [←orderedFilter]
    apply congrArg (List.map _)
    apply List.filter_congr
    intro i _
    cases hf : free i <;> simp [T,hf]
  have sub : ∀ i ∈ R.sort,id i ∈ F := fun _ h => (Finset.mem_filter.mp ((Finset.mem_sort _).mp h)).1
  dsimp only [nearB]
  rw [offersB_exact]
  dsimp only [nearInput]
  rw [ix]
  simp only [modelCode,model,affine,planCode,List.map_map,Function.comp_def,List.map_cons,List.map_nil]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  refine (priced_exact F (R.sort (· ≤ ·)) id sub g (true,0) price).trans ?_
  apply List.map_congr_left
  intro i _
  exact Prod.ext rfl (Prod.ext rfl (mul_comm _ _))

#print axioms nearB_exact
#print axioms nearB_poly
end
end KMeansLP.GridEncoding
