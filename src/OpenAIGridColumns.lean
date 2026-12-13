import OpenAIGridSelector
import OpenAIGridGroupTerms
import OpenAIGridStepExact
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

abbrev Groups := List (MarkCode × List ℕ)
def column (gs : Groups) (k : ℕ) :=
  (gs.filter (fun t => Poly.natMember (t.2,k))).map (fun t => t.1.2)

@[fun_prop] theorem column_poly : Poly (fun v : Groups × ℕ => column v.1 v.2) := by
  unfold column
  apply Poly.list_map
  · fun_prop
  · apply Poly.list_filter <;> fun_prop

variable {α : Type} [LinearOrder α] {n : ℕ}

def groupsOf (E : Finset α) (S : Finset (Fin n)) (D : α → Finset (Fin n)) : Groups :=
  S.sort.map (fun s => (tag (some s),(E.filter fun e => s ∈ D e).sort.map (position E)))

theorem column_exact (E : Finset α) (S : Finset (Fin n)) (D : α → Finset (Fin n))
    (e : α) (he : e ∈ E) (sub : D e ⊆ S) :
    column (groupsOf E S D) (position E e) = siteList (D e) := by
  have eq : S.filter (fun s => s ∈ D e) = D e := by
    ext s
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun h => sub h)
  simp only [column,groupsOf,List.filter_map,List.map_map,Function.comp_def,siteList]
  have ord := orderedFilter S (fun s => s ∈ D e)
  rw [eq] at ord
  rw [←ord]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  simp only [Poly.natMember_true,List.mem_map,Finset.mem_sort,Finset.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hi,h⟩,same⟩
    rwa [←(same_position E i e hi he).mp same]
  · exact fun h => ⟨e,⟨he,h⟩,rfl⟩

#print axioms column_exact
#print axioms column_poly
end
end KMeansLP.GridEncoding
