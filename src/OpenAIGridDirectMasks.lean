import OpenAIGridIndexedMasks
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

def directTest {ι κ : Type} [LinearOrder ι] (A : Finset ι) : Id ι κ → Bool
  | .direct a => decide (a ∈ A)
  | _ => false

theorem direct_order {ι κ : Type} [LinearOrder ι] [LinearOrder κ] (A : Finset ι) :
    (A.map (directLabel (κ:=κ))).sort = A.sort.map (Id.direct (κ:=κ)) := by
  refine List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _) ?_ ?_
  · rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    apply A.sortedLT_sort.pairwise.imp
    intro a b hab
    change Id.code (Id.direct a : Id ι κ) < Id.code (.direct b)
    simpa [Id.code] using hab
  · intro e; simp only [Finset.mem_sort,List.mem_map,Finset.mem_map,directLabel]
    rfl

theorem direct_filter {ι κ : Type} [LinearOrder ι] [LinearOrder κ] (F A : Finset ι) (S : Finset κ)
    (o : ι → Option κ) (sub : A ⊆ F) :
    (coordinates F S o).sort.filter (directTest A) =
      (pieces A o none).sort.map (Id.direct (κ:=κ)) := by
  have eq : (coordinates F S o).filter (fun a => directTest A a = true) =
      (pieces A o none).map (directLabel (κ:=κ)) := by
    apply Finset.ext
    intro e
    rw [Finset.mem_filter,Finset.mem_map]
    cases e with
    | direct p =>
      have mem : (Id.direct p : Id ι κ) ∈ coordinates F S o ↔ p ∈ pieces F o none := by
        simp only [coordinates,Finset.mem_union,Finset.mem_map]
        constructor
        · rintro ((⟨a,ma,eq⟩|⟨a,_,eq⟩)|⟨a,_,eq⟩)
          · exact (Id.direct.inj eq) ▸ ma
          · cases eq
          · cases eq
        · exact fun ma => Or.inl (Or.inl ⟨p,ma,rfl⟩)
      rw [mem,directTest,decide_eq_true_eq]
      constructor
      · rintro ⟨hp,ha⟩
        exact ⟨p,Finset.mem_filter.mpr ⟨ha,(Finset.mem_filter.mp hp).2⟩,rfl⟩
      · rintro ⟨i,hi,e⟩
        have eq : i = p := Id.direct.inj e
        subst i
        obtain ⟨ha,free⟩ := Finset.mem_filter.mp hi
        exact ⟨Finset.mem_filter.mpr ⟨sub ha,free⟩,ha⟩
    | transport s t =>
      constructor
      · intro h; cases h.2
      · rintro ⟨_,_,e⟩; cases e
    | extra t =>
      constructor
      · intro h; cases h.2
      · rintro ⟨_,_,e⟩; cases e
  rw [←direct_order,←eq,←orderedFilter]
  simp

def clientFlags (δ γ : ℚ) (z : GeometryData) (j : ℕ) :=
  let rows := starTables δ γ z
  (directPieces δ z).map (isAssigned (allocationRows z.1) j) ++
    (rows.2.1.map (fun _ => false) ++ rows.2.2.map (fun _ => false))

theorem directFlags_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    let z := encodedGeometry x h M
    (directPieces δ z).map (isAssigned (allocationRows z.1) j) =
      (pieces B.facilities B.owner none).sort.map (fun p => decide (p ∈ B.unit (enum x.I.clients j))) := by
  let z := encodedGeometry x h M
  let B := x.setup h M δ
  have align := projectedFilter (ordPieces x) (packPiece x) (origPiece x)
    (fun p => (ownerList δ z p).isEmpty) (fun p => decide (B.owner p = none))
    (isAssigned (allocationRows z.1) j) (fun p => decide (p ∈ B.unit (enum x.I.clients j)))
    (fun p hp => by rw [decide_eq_true_eq]; exact free_exact x h M δ hδ p hp)
    (fun p hp => by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact assigned_exact x h M δ j p hp)
  rw [pack_ord x h,ordered_labels x h M δ,orderedFilter] at align
  exact align

theorem clientFlags_exact (x : Instance) (h M δ γ : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    clientFlags δ γ (encodedGeometry x h M) j =
      (coordinates B.facilities B.reps B.owner).sort.map (directTest (B.unit (enum x.I.clients j))) := by
  dsimp only
  rw [sorted_coordinates,List.map_append,List.map_append,List.map_map,List.map_map,List.map_flatMap]
  unfold clientFlags starTables
  dsimp only
  apply congrArg₂ List.append
  · rw [directFlags_exact x h M δ hδ j]
    apply List.map_congr_left
    intro p _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_def,directTest,decide_eq_true_eq]
  apply congrArg₂ List.append
  · erw [pairRows_exact x h M δ hδ,List.map_flatMap,←repOrder x h M δ,List.flatMap_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro s _
    erw [List.map_map,List.map_map,List.map_map]
    rfl
  · erw [extraRows_exact x h M δ γ hδ,List.map_map,←repOrder x h M δ,List.map_map]
    rfl

def clientIndices (δ γ : ℚ) (z : GeometryData) (j : ℕ) := selectedIndices (clientFlags δ γ z j)

theorem clientIndices_exact (x : Instance) (h M δ γ : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    let B := x.setup h M δ
    let E := coordinates B.facilities B.reps B.owner
    clientIndices δ γ (encodedGeometry x h M) j =
      (pieces (B.unit (enum x.I.clients j)) B.owner none).sort.map (fun p => E.sort.idxOf (.direct p)) := by
  dsimp only
  let B := x.setup h M δ
  have sub : B.unit (enum x.I.clients j) ⊆ B.facilities := fun _ hp => (Finset.mem_filter.mp hp).1
  erw [clientIndices,clientFlags_exact x h M δ γ hδ j,selectedIndices_exact _ (Finset.sort_nodup _ _),
    direct_filter B.facilities _ B.reps B.owner sub,List.map_map]
  rfl

@[fun_prop] theorem clientIndices_poly (δ γ : ℚ) : Poly (fun v : GeometryData × ℕ => clientIndices δ γ v.1 v.2) := by
  unfold clientIndices clientFlags
  apply Poly.comp selectedIndices_poly
  apply Poly.comp Poly.list_append (g:=fun v : GeometryData × ℕ =>
    ((directPieces δ v.1).map (isAssigned (allocationRows v.1.1) v.2),
      (pairRows δ v.1).map (fun _ => false) ++ (extraRows δ γ v.1).map (fun _ => false)))
  apply Poly.pair
  · apply Poly.list_map
    · unfold isAssigned atPair atRat; fun_prop
    · exact Poly.comp (directPieces_poly δ) Poly.fst
  · apply Poly.comp Poly.list_append (g:=fun v : GeometryData × ℕ =>
      ((pairRows δ v.1).map (fun _ => false),(extraRows δ γ v.1).map (fun _ => false)))
    apply Poly.pair
    · apply Poly.list_map
      · fun_prop
      · exact Poly.comp (pairRows_poly δ) Poly.fst
    · apply Poly.list_map
      · fun_prop
      · exact Poly.comp (extraRows_poly δ γ) Poly.fst

#print axioms clientIndices_exact
end
end KMeansLP.GridEncoding
