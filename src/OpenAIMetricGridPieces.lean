import OpenAIMetricNearestUnits
import OpenAIGridCutList
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansNearestGrid KMeansNearestPieces KMeansPieces GridGeometry
open OAI.MetricKMedian Binary Binary.Automatic Preparation
open scoped BigOperators
noncomputable section

abbrev SplitInput := GridCutList.Raw
abbrev PieceRow := ℕ × ℚ × ℚ

def Instance.offered (x : Instance) (i : Fin x.F.card) := x.cap (enum x.F i)
def Instance.taken (x : Instance) (c : Fin x.I.clients.card) (i : Fin x.F.card) :=
  x.values (enum x.I.clients c) (enum x.F i)

def toSplit (v : Raw) : SplitInput := (v.1.2,allocationRows v)
@[fun_prop] theorem toSplit_poly : Poly toSplit := by unfold toSplit; fun_prop

theorem toSplit_exact (x : Instance) (h : ℚ) :
    toSplit (x.view h) = GridCutList.view x.offered x.taken := by
  apply Prod.ext
  · change ((QueryInput.ascending x.F).map _) = _
    rw [map_enum]
    apply congrArg List.ofFn
    funext a
    exact (extend_mem x.F _ (enum x.F a)).symm
  · exact allocationRows_exact x h

theorem cuts_exact (x : Instance) (i : Fin x.F.card) :
    GridCutList.cuts x.offered x.taken i =
      KMeansPieces.cuts x.I.clients (x.offered i) (fun j => x.values j (enum x.F i)) := by
  let a := enum x.F i
  have yp (a : x.F) : 0 ≤ x.cap a := by
    rw [Instance.cap,extend_mem]; exact ((MetricSolver.assignment x.I x.F x.eligible).boxed a).1
  have vp (j : Fin x.I.n) : 0 ≤ x.values j a := by
    unfold Instance.values
    rw [value_formula x.F x.cap (x.price j) a a.property (fun z hz => yp ⟨z,hz⟩)]
    exact le_min (yp a) (le_max_left _ _)
  have im : Finset.univ.image (fun c => x.taken c i) = x.I.clients.image (fun j => x.values j a) := by
    ext q
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨enum x.I.clients c,(enum x.I.clients c).property,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨c,hc⟩ := (enum x.I.clients).surjective ⟨j,hj⟩
      refine ⟨c,?_⟩
      simp only [Instance.taken,hc]; rfl
  unfold GridCutList.cuts KMeansPieces.cuts
  rw [im]
  ext q
  simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_insert,ne_eq]
  have nn (h : q = x.offered i ∨ q ∈ x.I.clients.image (fun j => x.values j a)) : 0 ≤ q := by
    rcases h with rfl | h
    · exact yp a
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h; exact vp j
  constructor
  · rintro ⟨mem,pos⟩; exact ⟨ne_of_gt pos,mem⟩
  · rintro ⟨ne,mem⟩; exact ⟨mem,lt_of_le_of_ne (nn mem) (Ne.symm ne)⟩

def intervals (ts : List ℚ) := ((0:ℚ)::ts).zip ts
theorem intervals_eq (q : ℚ) (ts : List ℚ) : (q::ts).zip ts = sequence q ts := by
  induction ts generalizing q with
  | nil => rfl
  | cons c ts ih => simp only [List.zip_cons_cons,KMeansPieces.sequence,ih]

def piecesAt (z : SplitInput × ℕ) :=
  (intervals (GridCutList.cutsData z)).map (fun p => (z.2,p))

def pieceList (v : Raw) : List PieceRow :=
  (List.range v.1.2.length).flatMap (fun i => piecesAt (toSplit v,i))

@[fun_prop] theorem intervals_poly : Poly intervals := by
  unfold intervals
  exact Poly.comp Poly.list_zip (Poly.pair (by fun_prop) (by fun_prop))
@[fun_prop] theorem piecesAt_poly : Poly piecesAt := by
  unfold piecesAt
  apply Poly.list_map
  · fun_prop
  · exact Poly.comp intervals_poly GridCutList.cutsData_poly
@[fun_prop] theorem pieceList_poly : Poly pieceList := by
  unfold pieceList
  apply Poly.list_flatMap
  · exact Poly.comp piecesAt_poly (g := fun z : Raw × ℕ => (toSplit z.1,z.2)) (by fun_prop)
  · exact Poly.comp Poly.list_indices (g := fun z : Raw => z.1.2) (by fun_prop)

theorem piecesAt_exact (x : Instance) (h : ℚ) (i : Fin x.F.card) :
    piecesAt (toSplit (x.view h),i.val) =
      (slices x.I.clients (x.offered i) (fun j => x.values j (enum x.F i))).map (fun p => (i.val,p)) := by
  simp only [piecesAt,toSplit_exact,GridCutList.cutsData_view,cuts_exact,intervals,intervals_eq,slices]

theorem pieceList_exact (x : Instance) (h : ℚ) :
    pieceList (x.view h) = (List.finRange x.F.card).flatMap (fun i =>
      (slices x.I.clients (x.offered i) (fun j => x.values j (enum x.F i))).map (fun p => (i.val,p))) := by
  unfold pieceList
  have size : (x.view h).1.2.length=x.F.card := by simp [Instance.view,QueryInput.ascending]
  have ranks (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [size,ranks,List.flatMap_map]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  exact piecesAt_exact x h i

def pieceProgram (h : ℚ) := (preparationProgram h).comp pieceList_poly.program

#print axioms pieceList_exact
#print axioms pieceProgram
end
end KMeansLP.GridEncoding
