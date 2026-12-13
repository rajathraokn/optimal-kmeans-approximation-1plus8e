import GridRepresentativeSelection
import OpenAIMetricNearestUnits
import OAI.Combinatorics.KMedian.Preparation.RepresentativeProgram

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansNearestGrid KMeansNearestPieces KMeansGridInput KMeansGridBundles
open GridGeometry MetricSolver QueryInput
open OAI.MetricKMedian Binary Binary.Automatic Preparation
noncomputable section

def Instance.setup (x : Instance) (h M δ : ℚ) : Setup (Fin x.I.n) :=
  prepare x.I.clients x.F x.I.d x.cap (floorValue h x.word) M δ

def Instance.clipped (x : Instance) (h : ℚ) (j : Fin x.I.n) :=
  max (x.billAt j) (floorValue h x.word)

theorem floored_exact (x : Instance) (h : ℚ) : floored (x.view h) =
    List.ofFn fun i => x.clipped h (enum x.I.clients i) := by
  simp only [floored,unitValues_exact,List.map_ofFn,Function.comp_def,Instance.clipped]
  rw [show floorValue h x.word = _ from floorValue_exact h x.I x.F x.eligible]
  rfl

theorem clipped_nonneg (x : Instance) (h : ℚ) (i : x.I.clients) : 0 ≤ x.clipped h i := by
  apply le_trans _ (le_max_left _ _)
  have := opening_data x.I.d x.I.clients x.F x.I.k (assignment x.I x.F x.eligible) ⟨i,i.property⟩
  rw [Instance.billAt,cost_enum x.F x.cap (x.price i) (fun a ha => (this.1 a ha).1) this.2.1 (fun _ _ => sq_nonneg _)]
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg (sq_nonneg _)
  rw [value_formula x.F x.cap (x.price i) _ (enum x.F j).property (fun a ha => (this.1 a ha).1)]
  exact le_min ((this.1 _ (enum x.F j).property).1) (le_max_left _ _)

def Instance.repInput (x : Instance) (h M : ℚ) : RationalRepresentatives.Program.Input :=
  ⟨x.I.clients.card,fun i => x.clipped h (enum x.I.clients i),
    fun i j => (x.I.d (enum x.I.clients j) (enum x.I.clients i))^2,4*M^2,Finset.univ⟩

def repRaw (M : ℚ) (v : Raw) : RationalRepresentatives.Program.Raw :=
  ((floored v,(v.2.1.2.map prices,4*(M*M))),v.1.1.1.map (fun _ => true))

@[fun_prop] theorem repRaw_poly (M : ℚ) : Poly (repRaw M) := by
  have sq : Poly (fun v : Raw => v.2.1.2.map prices) := by apply Poly.list_map <;> fun_prop
  have live : Poly (fun v : Raw => v.1.1.1.map (fun _ => true)) := by apply Poly.list_map <;> fun_prop
  unfold repRaw
  fun_prop (disch := assumption)

theorem repRaw_exact (x : Instance) (h M : ℚ) : repRaw M (x.view h) = (x.repInput h M).raw := by
  unfold repRaw
  rw [floored_exact]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_
  · change (submatrix x.I.d x.I.clients x.I.clients).map prices = List.ofFn (fun i =>
      List.ofFn (fun j => (x.I.d (enum x.I.clients j) (enum x.I.clients i))^2))
    simp only [submatrix_enum,List.map_ofFn,Function.comp_def,prices,pow_two]
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    rw [x.I.symmetry (enum x.I.clients i) (enum x.I.clients j)]
  · change 4*(M*M) = 4*M^2
    rw [pow_two]
  · change (siteIds x.I.clients).map (fun _ => true) = SparseGraph.ListOperation.setView
      (Finset.univ : Finset (Fin x.I.clients.card))
    simp only [siteIds,map_enum,List.map_ofFn,Function.comp_def,SparseGraph.ListOperation.setView,
      Finset.mem_univ,decide_true]

def Instance.repSet (x : Instance) (h M : ℚ) :=
  let v := x.repInput h M
  RationalRepresentatives.select v.d v.R v.M v.n v.U

theorem setup_reps (x : Instance) (h M δ : ℚ) :
    (x.setup h M δ).reps = (x.repSet h M).image (x.I.clients.orderEmbOfFin rfl) := by
  let C := x.I.clients
  let e := C.orderEmbOfFin (k:=C.card) rfl
  let d := fun a b => x.I.d (e a) (e b)
  let V := fun i => x.clipped h (e i)
  have diag (i) : (d i i)^2 ≤ 4*M^2*V i := by
    dsimp [d,V]
    rw [x.I.diagonal,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (clipped_nonneg x h (enum C i))
  have map := representatives_map e (x.clipped h) x.I.d M (List.finRange C.card)
  rw [Finset.listMap_orderEmbOfFin_finRange] at map
  change (representatives C.sort (x.clipped h) x.I.d M).toFinset = _
  have image (l : List (Fin C.card)) : (l.map e).toFinset = l.toFinset.image e := by
    ext z
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
  rw [map,image,representatives_all d V M diag]
  rfl

def representativeProgram (h M : ℚ) :
    PolyProgram Instance.word enc (fun x => SparseGraph.ListOperation.setView (x.repSet h M)) := by
  let data := (preparationProgram h).comp (repRaw_poly M).program
  let input : PolyProgram Instance.word RationalRepresentatives.Program.Input.encode (fun x => x.repInput h M) :=
    data.recode id (fun _ => rfl) (fun x => congrArg enc (repRaw_exact x h M))
  exact input.comp RationalRepresentatives.Program.program

#print axioms setup_reps
#print axioms representativeProgram
end
end KMeansLP.GridEncoding
