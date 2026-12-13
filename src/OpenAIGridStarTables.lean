import OpenAIMetricStarCoordinates
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder

abbrev DirectRow := PieceRow × ℚ × List ℕ
abbrev TransportRow := (ℕ × ℕ) × ℚ
abbrev ExtraRow := ℕ × ℚ
abbrev StarTables := List DirectRow × (List TransportRow × List ExtraRow)

def directPieces (δ : ℚ) (z : GeometryData) := (pieceList z.1).filter (fun p => (ownerList δ z p).isEmpty)
def directTargets (δ : ℚ) (z : GeometryData) (p : PieceRow) :=
  (idsTrue z.2).filter (fun s => outsideBit δ z s p)

def directRows (δ : ℚ) (z : GeometryData) : List DirectRow :=
  (directPieces δ z).map (fun p => (p,p.2.2-p.2.1,directTargets δ z p))

def pairRows (δ : ℚ) (z : GeometryData) : List TransportRow :=
  (idsTrue z.2).flatMap (fun s => (idsTrue z.2).map (fun t => ((s,t),transportData δ z s t)))

def extraRows (δ γ : ℚ) (z : GeometryData) : List ExtraRow :=
  (idsTrue z.2).map (fun s => (s,γ*deficitData δ z s))

def starTables (δ γ : ℚ) (z : GeometryData) : StarTables := (directRows δ z,pairRows δ z,extraRows δ γ z)

@[fun_prop] theorem directPieces_poly (δ : ℚ) : Poly (directPieces δ) := by
  unfold directPieces
  apply Poly.list_filter
  · exact Poly.comp Poly.list_empty (ownerList_poly δ)
  · exact Poly.comp pieceList_poly (g := fun z : GeometryData => z.1) (by fun_prop)

@[fun_prop] theorem directTargets_poly (δ : ℚ) : Poly (fun v : GeometryData × PieceRow => directTargets δ v.1 v.2) := by
  unfold directTargets
  apply Poly.list_filter
  · exact Poly.comp (outsideBit_poly δ) (g := fun z : (GeometryData × PieceRow) × ℕ => (z.1.1,z.2,z.1.2)) (by fun_prop)
  · exact Poly.comp idsTrue_poly (g := fun z : GeometryData × PieceRow => z.1.2) (by fun_prop)

@[fun_prop] theorem directRows_poly (δ : ℚ) : Poly (directRows δ) := by
  unfold directRows
  apply Poly.list_map
  · apply Poly.pair
    · fun_prop
    · exact Poly.pair (by fun_prop) (directTargets_poly δ)
  · exact directPieces_poly δ

@[fun_prop] theorem pairRows_poly (δ : ℚ) : Poly (pairRows δ) := by
  unfold pairRows
  apply Poly.list_flatMap
  · apply Poly.list_map
    · apply Poly.pair
      · fun_prop
      · exact Poly.comp (transportData_poly δ) (g := fun v : (GeometryData × ℕ) × ℕ => (v.1.1,v.1.2,v.2)) (by fun_prop)
    · exact Poly.comp idsTrue_poly (g := fun v : GeometryData × ℕ => v.1.2) (by fun_prop)
  · exact Poly.comp idsTrue_poly (g := fun z : GeometryData => z.2) (by fun_prop)

@[fun_prop] theorem extraRows_poly (δ γ : ℚ) : Poly (extraRows δ γ) := by
  unfold extraRows
  apply Poly.list_map
  · have m := deficitData_poly δ
    apply Poly.pair
    · fun_prop
    · fun_prop (disch := assumption)
  · exact Poly.comp idsTrue_poly (g := fun z : GeometryData => z.2) (by fun_prop)

def starTablesProgram (h M δ γ : ℚ) : PolyProgram Instance.query enc
    (fun x => starTables δ γ (encodedGeometry x h M)) :=
  fromQuery ((geometryProgram h M).comp
    (Poly.pair (directRows_poly δ) (Poly.pair (pairRows_poly δ) (extraRows_poly δ γ))).program)

theorem directPieces_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (p : OrdPiece x) :
    packPiece x p ∈ directPieces δ (encodedGeometry x h M) ↔
      origPiece x p ∈ pieces (x.setup h M δ).facilities (x.setup h M δ).owner none := by
  rcases p with ⟨i,lo,hi⟩
  let B := x.setup h M δ
  let pp := ((enum x.F i : Fin x.I.n),lo,hi)
  change (i.val,lo,hi) ∈ (pieceList (x.view h)).filter _ ↔ pp ∈ _
  rw [List.mem_filter,pieces,Finset.mem_filter]
  have mem := mem_piece x h M δ i lo hi
  constructor
  · rintro ⟨hm,free⟩
    obtain ⟨o,how,ho⟩ := owner_exact x h M δ hδ i lo hi hm
    refine ⟨mem.mp hm,?_⟩
    rw [how] at free
    exact ho.trans (by cases o <;> simp_all)
  · rintro ⟨hm,free⟩
    have row := mem.mpr hm
    obtain ⟨o,how,ho⟩ := owner_exact x h M δ hδ i lo hi row
    refine ⟨row,?_⟩
    rw [how]
    change B.owner pp = _ at ho
    rw [free] at ho
    cases o with
    | none => rfl
    | some t => cases ho

theorem targets_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (p : OrdPiece x) (hp : p ∈ ordPieces x)
    (s : Fin x.I.clients.card) :
    s.val ∈ directTargets δ (encodedGeometry x h M) (packPiece x p) ↔ (enum x.I.clients s : Fin x.I.n) ∈
      targets (x.setup h M δ).reps (x.setup h M δ).unit (x.setup h M δ).owner (.direct (origPiece x p)) := by
  unfold directTargets
  rw [List.mem_filter]
  rw [outside_exact x h M δ hδ s p hp,targets,Finset.mem_filter]
  apply and_congr_left
  intro _
  change s.val ∈ idsTrue (SparseGraph.ListOperation.setView (x.repSet h M)) ↔ _
  rw [mem_ids,rep_mem]
  exact ⟨by rintro ⟨b,hb,eq⟩; exact Fin.ext eq ▸ hb,fun hs => ⟨s,hs,rfl⟩⟩

theorem pairRows_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) :
    pairRows δ (encodedGeometry x h M) = (x.repSet h M).sort.flatMap (fun s =>
      (x.repSet h M).sort.map (fun t => ((s.val,t.val),wt (x.setup h M δ).unit (x.setup h M δ).owner
        (fun p => heft p.2) 0 (.transport (enum x.I.clients s) (enum x.I.clients t))))) := by
  unfold pairRows
  change (idsTrue (SparseGraph.ListOperation.setView _)).flatMap _ = _
  rw [ids_sorted,List.flatMap_map]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s _
  change (idsTrue (SparseGraph.ListOperation.setView _)).map _ = _
  rw [ids_sorted,List.map_map]
  apply List.map_congr_left
  intro t _
  exact congrArg (fun q => ((s.val,t.val),q)) (transportData_exact x h M δ hδ s t)

theorem extraRows_exact (x : Instance) (h M δ γ : ℚ) (hδ : 0 ≤ δ) :
    extraRows δ γ (encodedGeometry x h M) = (x.repSet h M).sort.map (fun s =>
      (s.val,wt (x.setup h M δ).unit (x.setup h M δ).owner (fun p => heft p.2) γ (.extra (enum x.I.clients s)))) := by
  unfold extraRows
  change (idsTrue (SparseGraph.ListOperation.setView _)).map _ = _
  rw [ids_sorted,List.map_map]
  apply List.map_congr_left
  intro s _
  exact congrArg (fun q => (s.val,γ*q)) (deficitData_exact x h M δ hδ s)

#print axioms starTablesProgram
#print axioms directPieces_exact
#print axioms targets_exact
#print axioms pairRows_exact
#print axioms extraRows_exact
end
end KMeansLP.GridEncoding
