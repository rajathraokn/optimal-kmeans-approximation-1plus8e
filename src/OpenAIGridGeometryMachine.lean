import OpenAIMetricGridPieces
import OpenAIMetricRepresentatives
import GridBundleComparison
import GridOwnerEnumeration
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansNearestGrid KMeansNearestPieces KMeansPieces KMeansConcreteBundles
open GridGeometry QueryInput OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : DecidableEq (Label (Fin n)) :=
  (@KMeansGridInput.labelOrder (Fin n) _).toDecidableEq

def atRat (xs : List ℚ) (i : ℕ) := xs[i]?.getD 0
def atPair (xs : List (List ℚ)) (i j : ℕ) := atRat (xs[i]?.getD []) j
def inMask (xs : List Bool) (i : ℕ) := xs[i]?.getD false
def idsTrue (xs : List Bool) := (List.range xs.length).filter (fun i => inMask xs i)
def isAssigned (alloc : List (List ℚ)) (c : ℕ) (p : PieceRow) := decide (p.2.2 ≤ atPair alloc c p.1)

abbrev BundleData := (List (List ℚ) × List (List ℚ)) × List ℕ
def testBundle (δ : ℚ) (data : BundleData) (c : ℕ) (p : PieceRow) :=
  (data.2.map (fun t => decide (t=c) || decide (atPair data.1.1 c p.1 ≤ δ*atPair data.1.2 c t))).all id

abbrev GeometryData := (Raw × List Bool)
def bundleData (z : GeometryData) : BundleData := (z.1.2.1,idsTrue z.2)
def memberBit (δ : ℚ) (z : GeometryData) (c : ℕ) (p : PieceRow) :=
  isAssigned (allocationRows z.1) c p && testBundle δ (bundleData z) c p

def ownerList (δ : ℚ) (z : GeometryData) (p : PieceRow) :=
  ((idsTrue z.2).filter (fun c => memberBit δ z c p)).take 1

@[fun_prop] theorem idsTrue_poly : Poly idsTrue := by unfold idsTrue inMask; apply Poly.list_filter <;> fun_prop
@[fun_prop] theorem testBundle_poly (δ : ℚ) :
    Poly (fun z : BundleData × ℕ × PieceRow => testBundle δ z.1 z.2.1 z.2.2) := by
  unfold testBundle atPair atRat
  apply Poly.comp Poly.bool_all
  apply Poly.list_map <;> fun_prop
@[fun_prop] theorem memberBit_poly (δ : ℚ) :
    Poly (fun z : GeometryData × ℕ × PieceRow => memberBit δ z.1 z.2.1 z.2.2) := by
  unfold memberBit
  have asg : Poly (fun z : GeometryData × ℕ × PieceRow => isAssigned (allocationRows z.1.1) z.2.1 z.2.2) := by
    unfold isAssigned atPair atRat; fun_prop
  have test : Poly (fun z : GeometryData × ℕ × PieceRow => testBundle δ (bundleData z.1) z.2.1 z.2.2) := by
    apply Poly.comp (testBundle_poly δ) (g := fun z : GeometryData × ℕ × PieceRow => (bundleData z.1,z.2)); unfold bundleData; fun_prop
  fun_prop (disch := assumption)
@[fun_prop] theorem ownerList_poly (δ : ℚ) : Poly (fun z : GeometryData × PieceRow => ownerList δ z.1 z.2) := by
  unfold ownerList
  have filter : Poly (fun z : GeometryData × PieceRow => (idsTrue z.1.2).filter (fun c => memberBit δ z.1 c z.2)) := by
    apply Poly.list_filter
    · exact Poly.comp (memberBit_poly δ) (g := fun w : (GeometryData × PieceRow) × ℕ => (w.1.1,w.2,w.1.2)) (by fun_prop)
    · fun_prop
  have one : Poly (fun _ : GeometryData × PieceRow => (1:ℕ)) := by fun_prop
  have run := Poly.comp (Poly.list_take (α:=ℕ)) (Poly.pair filter one)
  exact run

def encodedGeometry (x : Instance) (h M : ℚ) : GeometryData :=
  (x.view h,SparseGraph.ListOperation.setView (x.repSet h M))

theorem mem_ids {n : ℕ} (S : Finset (Fin n)) (v : ℕ) :
    v ∈ idsTrue (SparseGraph.ListOperation.setView S) ↔ ∃ i ∈ S, (i:ℕ) = v := by
  simp only [idsTrue,inMask,SparseGraph.ListOperation.setView,List.mem_filter,List.mem_range,List.length_ofFn,
    List.getElem?_ofFn]
  by_cases hv : v<n
  · simp only [hv,dite_true,Option.getD_some,decide_eq_true_eq,true_and]
    exact ⟨fun h => ⟨⟨v,hv⟩,h,rfl⟩,by rintro ⟨i,hi,rfl⟩; exact hi⟩
  · constructor
    · intro h; exact (hv h.1).elim
    · rintro ⟨i,_,rfl⟩; exact (hv i.isLt).elim

theorem mem_piece (x : Instance) (h M δ : ℚ) (i : Fin x.F.card) (lo hi : ℚ) :
    (i.val,lo,hi) ∈ pieceList (x.view h) ↔
      ((enum x.F i : Fin x.I.n),lo,hi) ∈ (x.setup h M δ).facilities := by
  rw [pieceList_exact]
  change _ ↔ _ ∈ table x.F x.I.clients x.cap x.values
  rw [table_mem]
  simp only [List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,Prod.mk.injEq,
    (enum x.F i).property]
  constructor
  · rintro ⟨j,p,hp,e,ep⟩
    have := Fin.ext e; subst j; subst p; exact hp
  · intro hm
    exact ⟨i,(lo,hi),hm,rfl,rfl⟩

theorem rep_mem (x : Instance) (h M δ : ℚ) (c : Fin x.I.clients.card) :
    (enum x.I.clients c : Fin x.I.n) ∈ (x.setup h M δ).reps ↔ c ∈ x.repSet h M := by
  rw [setup_reps]
  let e := x.I.clients.orderEmbOfFin (k:=x.I.clients.card) rfl
  change e c ∈ (x.repSet h M).image e ↔ _
  constructor
  · intro hm
    obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp hm
    exact e.injective eq ▸ hb
  · exact fun hc => Finset.mem_image.mpr ⟨c,hc,rfl⟩

private theorem tab {n m : ℕ} (v : Fin n → Fin m → ℚ) (i : Fin n) (j : Fin m) :
    atPair (List.ofFn fun a => List.ofFn (v a)) i.val j.val = v i j := by
  simp only [atPair,atRat,List.getElem?_ofFn,dite_eq_left i.isLt,dite_eq_left j.isLt,Option.getD_some]

set_option maxHeartbeats 1500000 in
theorem bundle_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ)
    (c : Fin x.I.clients.card) (i : Fin x.F.card) (lo hi : ℚ)
    (mem : (i.val,lo,hi) ∈ pieceList (x.view h)) :
    memberBit δ (encodedGeometry x h M) c.val (i.val,lo,hi) = true ↔
      ((enum x.F i : Fin x.I.n),lo,hi) ∈ (x.setup h M δ).bundle (enum x.I.clients c) := by
  let B := x.setup h M δ
  let a := (enum x.F i : Fin x.I.n)
  let j := (enum x.I.clients c : Fin x.I.n)
  let p := (a,lo,hi)
  have facility : p ∈ B.facilities := (mem_piece x h M δ i lo hi).mp mem
  change _ ↔ p ∈ bundle B.reps x.I.d B.unit (fun s z => x.I.d s z.1) δ j
  rw [bundle_test _ _ _ _ _ hδ]
  have asg : isAssigned (allocationRows (x.view h)) c.val (i.val,lo,hi) = true ↔ p ∈ B.unit j := by
    have unit : B.unit j = B.facilities.filter (fun z => z.2.2 ≤ x.values j z.1) := rfl
    rw [unit,Finset.mem_filter,and_iff_right facility]
    simp only [isAssigned,allocationRows_exact,tab,decide_eq_true_eq]
    rfl
  change (isAssigned (allocationRows (x.view h)) c.val (i.val,lo,hi) && testBundle δ (bundleData (encodedGeometry x h M)) c.val (i.val,lo,hi)) = true ↔ _
  rw [Bool.and_eq_true,asg]
  apply and_congr_right
  intro _
  simp only [testBundle,bundleData,encodedGeometry,Instance.view,submatrix_enum,List.all_map,Function.comp_def,id_eq,List.all_eq_true,
    Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro tests s hs ne
    rw [setup_reps x h M δ] at hs
    obtain ⟨t,mt,rfl⟩ := Finset.mem_image.mp hs
    have test := tests t.val ((mem_ids _ _).mpr ⟨t,mt,rfl⟩)
    rcases test with same | bound
    · exact (ne (congrArg (fun u => (enum x.I.clients u : Fin x.I.n)) (Fin.ext same))).elim
    · simp only [tab] at bound
      exact bound
  · intro all t ht
    obtain ⟨b,mb,rfl⟩ := (mem_ids _ _).mp ht
    by_cases same : b=c
    · exact Or.inl (congrArg Fin.val same)
    · right
      have ne : (enum x.I.clients b : Fin x.I.n) ≠ j := fun eq => same ((enum x.I.clients).injective (Subtype.ext eq))
      have cc := tab (fun (u v : Fin x.I.clients.card) => x.I.d (enum x.I.clients u) (enum x.I.clients v)) c b
      have cf := tab (fun (u : Fin x.I.clients.card) (v : Fin x.F.card) => x.I.d (enum x.I.clients u) (enum x.F v)) c i
      rw [cc,cf]
      exact all _ ((rep_mem x h M δ b).mpr mb) ne

theorem ids_sorted {n : ℕ} (S : Finset (Fin n)) :
    idsTrue (SparseGraph.ListOperation.setView S) = S.sort.map Fin.val := by
  apply List.SortedLT.eq_of_mem_iff
  · exact ((List.sortedLT_range _).pairwise.filter _).sortedLT
  · rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    exact S.sortedLT_sort.pairwise
  · intro j
    rw [mem_ids]
    simp only [List.mem_map,Finset.mem_sort]

theorem owner_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ)
    (i : Fin x.F.card) (lo hi : ℚ) (mem : (i.val,lo,hi) ∈ pieceList (x.view h)) :
    ∃ o : Option (Fin x.I.clients.card),
      ownerList δ (encodedGeometry x h M) (i.val,lo,hi) = o.toList.map Fin.val ∧
      (x.setup h M δ).owner ((enum x.F i : Fin x.I.n),lo,hi) =
        o.map (x.I.clients.orderEmbOfFin rfl) := by
  let B := x.setup h M δ
  let p := ((enum x.F i : Fin x.I.n),lo,hi)
  let e := x.I.clients.orderEmbOfFin (k:=x.I.clients.card) rfl
  let S := x.repSet h M
  let test := fun c : Fin x.I.clients.card => decide (p ∈ B.bundle (e c))
  refine ⟨S.sort.find? test,?_,?_⟩
  · have eq : (fun c : Fin x.I.clients.card =>
        memberBit δ (encodedGeometry x h M) c.val (i.val,lo,hi)) = test := by
      funext c
      apply Bool.eq_iff_iff.mpr
      rw [show test c = decide (p ∈ B.bundle (e c)) from rfl,decide_eq_true_eq]
      exact bundle_exact x h M δ hδ c i lo hi mem
    unfold ownerList
    rw [scan_list]
    change ((idsTrue (SparseGraph.ListOperation.setView S)).find? _).toList = _
    rw [ids_sorted,List.find?_map]
    rw [Option.toList_map]
    apply congrArg (fun o : Option (Fin x.I.clients.card) => o.toList.map Fin.val)
    exact congrArg (fun f => S.sort.find? f) eq
  · change owner B.reps B.bundle p = _
    rw [setup_reps x h M δ]
    exact owner_scan e S B.bundle p

def geometryProgram (h M : ℚ) :
    Binary.PolyProgram Instance.word enc (fun x => encodedGeometry x h M) :=
  (preparationProgram h).fanout (representativeProgram h M)

def ownerProgram (h M δ : ℚ) :
    Binary.PolyProgram Instance.word enc (fun x =>
      (pieceList (x.view h)).map (fun p => ownerList δ (encodedGeometry x h M) p)) := by
  have scan : Poly (fun z : GeometryData × List PieceRow => z.2.map (fun p => ownerList δ z.1 p)) := by
    apply Poly.list_map
    · exact Poly.comp (ownerList_poly δ) (g := fun w : (GeometryData × List PieceRow) × PieceRow => (w.1.1,w.2)) (by fun_prop)
    · fun_prop
  exact ((geometryProgram h M).fanout (pieceProgram h)).comp scan.program

#print axioms ownerProgram
#print axioms owner_exact
#print axioms bundle_exact
end
end KMeansLP.GridEncoding
