import OpenAIGridInitialPoints
import OpenAIGridClientCharges

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

theorem projectedFilter {α β γ η : Type*} (l : List α) (f : α → β) (g : α → γ) (p : β → Bool) (q : γ → Bool)
    (a : β → η) (b : γ → η) (same : ∀ i ∈ l,p (f i) = true ↔ q (g i) = true)
    (val : ∀ i ∈ l,a (f i) = b (g i)) :
    ((l.map f).filter p).map a = ((l.map g).filter q).map b := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have eq := Bool.eq_iff_iff.mpr (same i (by simp))
    have tl := ih (fun j hj => same j (by simp [hj])) (fun j hj => val j (by simp [hj]))
    cases h : q (g i) <;> simp only [List.map_cons,List.filter_cons,eq,h,ite_false,Bool.false_eq_true,
      ite_true,List.map_cons,tl,val i (by simp)]

theorem orderedFilter {α : Type*} [LinearOrder α] (S : Finset α) (q : α → Prop) [DecidablePred q] :
    S.sort.filter (fun a => decide (q a)) = (S.filter q).sort := by
  apply List.SortedLT.eq_of_mem_iff (S.sortedLT_sort.pairwise.filter _).sortedLT (Finset.sortedLT_sort _)
  intro a; simp only [List.mem_filter,Finset.mem_sort,Finset.mem_filter,decide_eq_true_eq]

theorem sortedRepImage {α β : Type*} [LinearOrder α] [LinearOrder β] (S : Finset α) (e : α ↪o β) :
    S.sort.map e = (S.image e).sort := by
  apply List.SortedLT.eq_of_mem_iff
  · rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    exact S.sortedLT_sort.pairwise.imp (fun h => e.strictMono h)
  · exact (S.image e).sortedLT_sort
  · intro j; simp only [List.mem_map,Finset.mem_sort,Finset.mem_image]

theorem repOrder (x : Instance) (h M δ : ℚ) :
    (x.repSet h M).sort.map (fun s => (enum x.I.clients s : Fin x.I.n)) = (x.setup h M δ).reps.sort := by
  rw [setup_reps]; exact sortedRepImage (x.repSet h M) (x.I.clients.orderEmbOfFin rfl)

theorem directPoints_ordered (x : Instance) (h M δ γ : ℚ) (hδ : 0 ≤ δ) (Δ : ℕ) :
    let B := x.setup h M δ
    let row := truePoint Δ (wt B.unit B.owner (fun p => heft p.2) γ) (signed B.reps B.unit B.owner)
    ((directRows δ (encodedGeometry x h M)).map (fun r => initial Δ r.2.1 (1-(r.2.2.length:ℚ)))) =
      (pieces B.facilities B.owner none).sort.map (fun p => row (.direct p)) := by
  let B := x.setup h M δ
  let z := encodedGeometry x h M
  let row := truePoint Δ (wt B.unit B.owner (fun p => heft p.2) γ) (signed B.reps B.unit B.owner)
  dsimp only
  unfold directRows directPieces
  rw [List.map_map]
  change ((pieceList (x.view h)).filter _).map _ = _
  rw [←pack_ord]
  have align := projectedFilter (ordPieces x) (packPiece x) (origPiece x)
    (fun p => (ownerList δ z p).isEmpty) (fun p => decide (B.owner p = none))
    (fun p => initial Δ (p.2.2-p.2.1) (1-((directTargets δ z p).length:ℚ))) (fun p => row (.direct p))
    (fun p hp => by rw [decide_eq_true_eq]; exact free_exact x h M δ hδ p hp)
    (fun p hp => directPoint_exact x h M δ γ hδ Δ p hp)
  rw [ordered_labels x h M δ,orderedFilter] at align
  exact align

theorem pointRows_exact (x : Instance) (h M δ γ : ℚ) (hδ : 0 ≤ δ) (Δ : ℕ) :
    let B := x.setup h M δ
    let row := truePoint Δ (wt B.unit B.owner (fun p => heft p.2) γ) (signed B.reps B.unit B.owner)
    pointRows Δ (starTables δ γ (encodedGeometry x h M)) =
      (coordinates B.facilities B.reps B.owner).sort.map row := by
  let B := x.setup h M δ
  let m := wt B.unit B.owner (fun p => heft p.2) γ
  let row := truePoint Δ m (signed B.reps B.unit B.owner)
  dsimp only
  rw [sorted_coordinates,List.map_append,List.map_append,List.map_map,List.map_map,List.map_flatMap]
  unfold pointRows starTables
  dsimp only [Prod.fst,Prod.snd]
  apply congrArg₂ List.append
  · exact directPoints_ordered x h M δ γ hδ Δ
  apply congrArg₂ List.append
  · erw [pairRows_exact x h M δ hδ,List.map_flatMap,←repOrder x h M δ,List.flatMap_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_def,List.map_map]
    erw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro t _
    exact transportPoint_exact Δ B.reps B.unit B.owner m _ _
  · erw [extraRows_exact x h M δ γ hδ,List.map_map,←repOrder x h M δ,List.map_map]
    apply List.map_congr_left
    intro s _
    exact extraPoint_exact Δ B.reps B.unit B.owner m _

theorem initialWords_exact (x : Instance) (h M δ γ : ℚ) (hδ : 0 ≤ δ) (Δ : ℕ) :
    let B := x.setup h M δ
    initialWords h M δ γ Δ x.query =
      enc ((coordinates B.facilities B.reps B.owner).sort.map
        (truePoint Δ (wt B.unit B.owner (fun p => heft p.2) γ) (signed B.reps B.unit B.owner))) := by
  have eq : x.query = x.word := (word_queryCode x).symm
  dsimp only
  rw [initialWords,eq,gridInput_exact,WordReader.read_enc,starsFromRaw,geometryOf_exact,pointRows_exact x h M δ γ hδ Δ]

#print axioms initialWords_exact
end
end KMeansLP.GridEncoding
