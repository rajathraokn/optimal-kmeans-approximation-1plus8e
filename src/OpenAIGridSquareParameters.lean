import OpenAIGridClientCharges

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder

abbrev SquareParams := ℚ × ℚ × ℚ
def nearParams (δ g p0 L ν : ℚ) (z : GeometryData) (j : ℕ) : List SquareParams :=
  (g,freeMass δ z j,L*2/(4*ν)) ::
    (idsTrue z.2).map (fun s => (g,deficitData δ z s,L*(2*(1/p0)*clientOverlap δ z j s)/(4*ν)))
def penaltyParams (δ γ g : ℚ) (z : GeometryData) : List SquareParams :=
  (idsTrue z.2).map (fun s => (g,(1+γ)*deficitData δ z s,4))

@[fun_prop] theorem overlap_poly (δ : ℚ) : Poly (fun v : GeometryData × ℕ × ℕ => clientOverlap δ v.1 v.2.1 v.2.2) := by
  have num := Poly.comp (chargeSum_poly δ false) (g:=fun v : GeometryData × ℕ × ℕ => (v.1,((true,(1:ℕ)),v.2))) (by fun_prop)
  have den := Poly.comp (ownerMass_poly δ) (g:=fun v : GeometryData × ℕ × ℕ => (v.1,v.2.2)) (by fun_prop)
  unfold clientOverlap
  fun_prop (disch := assumption)

@[fun_prop] theorem nearParams_poly (δ g p0 L ν : ℚ) :
    Poly (fun v : GeometryData × ℕ => nearParams δ g p0 L ν v.1 v.2) := by
  have free := Poly.comp (chargeSum_poly δ false) (g:=fun v : GeometryData × ℕ => (v.1,((true,(0:ℕ)),v.2,v.2))) (by fun_prop)
  have hd := Poly.comp (deficitData_poly δ) (g:=fun v : (GeometryData × ℕ) × ℕ => (v.1.1,v.2)) (by fun_prop)
  have ov := Poly.comp (overlap_poly δ) (g:=fun v : (GeometryData × ℕ) × ℕ => (v.1.1,v.1.2,v.2)) (by fun_prop)
  let tail := fun v : GeometryData × ℕ => (idsTrue v.1.2).map
    (fun s => (g,deficitData δ v.1 s,L*(2*(1/p0)*clientOverlap δ v.1 v.2 s)/(4*ν)))
  have ht : Poly tail := by
    apply Poly.list_map
    · fun_prop (disch := assumption)
    · exact Poly.comp idsTrue_poly (g:=fun v : GeometryData × ℕ => v.1.2) (by fun_prop)
  apply Poly.comp Poly.list_cons (g:=fun v : GeometryData × ℕ => ((g,freeMass δ v.1 v.2,L*2/(4*ν)),tail v))
  apply Poly.pair _ ht
  unfold freeMass
  fun_prop (disch := assumption)

@[fun_prop] theorem penaltyParams_poly (δ γ g : ℚ) : Poly (penaltyParams δ γ g) := by
  unfold penaltyParams
  have hd := deficitData_poly δ
  apply Poly.list_map
  · fun_prop (disch := assumption)
  · exact Poly.comp idsTrue_poly (g:=fun v : GeometryData => v.2) (by fun_prop)

private theorem sortImage {α β : Type*} [LinearOrder α] [LinearOrder β] (S : Finset α) (e : α ↪o β) :
    S.sort.map e = (S.image e).sort := by
  apply List.SortedLT.eq_of_mem_iff
  · rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    exact S.sortedLT_sort.pairwise.imp (fun h => e.strictMono h)
  · exact (S.image e).sortedLT_sort
  · intro j; simp only [List.mem_map,Finset.mem_sort,Finset.mem_image]

private theorem repSort (x : Instance) (h M δ : ℚ) :
    (x.repSet h M).sort.map (fun s => (enum x.I.clients s : Fin x.I.n)) = (x.setup h M δ).reps.sort := by
  rw [setup_reps]; exact sortImage (x.repSet h M) (x.I.clients.orderEmbOfFin rfl)

def numbers {ι κ : Type*} (t : MassTerm ι κ) : SquareParams := (t.g,t.center,t.weight)

theorem nearParams_exact (x : Instance) (h M δ g p0 L ν : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    let a := (enum x.I.clients j : Fin x.I.n)
    nearParams δ g p0 L ν (encodedGeometry x h M) j =
      (nearObjective (B.unit a) B.facilities B.reps B.unit B.owner (fun p => heft p.2)
        (fun p => (x.I.d a p.1)^2) g p0 L ν).squares.map numbers := by
  dsimp only
  unfold nearParams nearObjective
  rw [List.map_cons]
  apply congrArg₂ List.cons
  · unfold numbers
    rw [freeMass_exact x h M δ hδ j]
  · change (idsTrue (SparseGraph.ListOperation.setView _)).map _ = _
    rw [ids_sorted,←repSort x h M δ]
    simp only [List.map_map,Function.comp_def]
    erw [List.map_map]
    apply List.map_congr_left
    intro s _
    dsimp only [numbers,Function.comp_def]
    rw [overlap_exact x h M δ hδ j s,deficitData_exact x h M δ hδ s]

theorem penaltyParams_exact (x : Instance) (h M δ γ g : ℚ) (hδ : 0 ≤ δ) :
    let B := x.setup h M δ
    penaltyParams δ γ g (encodedGeometry x h M) =
      (penaltyObjective B.facilities B.reps B.unit B.owner (fun p => heft p.2) γ g).squares.map numbers := by
  dsimp only
  unfold penaltyParams penaltyObjective
  change (idsTrue (SparseGraph.ListOperation.setView _)).map _ = _
  rw [ids_sorted,←repSort x h M δ]
  simp only [List.map_map,Function.comp_def]
  erw [List.map_map]
  apply List.map_congr_left
  intro s _
  dsimp only [numbers,Function.comp_def]
  rw [deficitData_exact x h M δ hδ s]

#print axioms nearParams_exact
#print axioms penaltyParams_exact
end
end KMeansLP.GridEncoding
