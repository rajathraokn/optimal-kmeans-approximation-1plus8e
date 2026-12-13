import OpenAIPhysicalGraphLaw
import ClaudeBranchSource
import OAI.Combinatorics.KMedian.Binary.BinaryAutoFiniteLists
import OAI.Combinatorics.KMedian.Geometry.GraphListOperations

/-! Expand the compact active-target by active-provider matrix into the full
provider-major graph word used by the physical transition program. -/
namespace KMeansPhysicalCopies.GraphOutput
open OAI.MetricKMedian Binary Binary.Automatic SparseGraph KMeansRounding Finset

abbrev Table := List (List Bool)

def graphPairs (x : List ℕ × Table) : List (ℕ × ℕ) :=
  (x.1.zip x.2).flatMap fun row =>
    ((x.1.zip row.2).filter fun hb => hb.2).map fun hb => (row.1,hb.1)

@[fun_prop] theorem graphPairs_poly : Poly graphPairs := by
  unfold graphPairs
  apply Poly.list_flatMap
  · apply Poly.list_map
    · fun_prop
    · apply Poly.list_filter <;> fun_prop
  · fun_prop

def hasEdge (x : List (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  (x.1.map (fun p => decide (p.1=x.2.1) && decide (p.2=x.2.2))).any id

@[fun_prop] theorem hasEdge_poly : Poly hasEdge := by
  unfold hasEdge
  apply Poly.comp Poly.bool_any
  apply Poly.list_map <;> fun_prop

theorem hasEdge_true (es : List (ℕ × ℕ)) (i h : ℕ) :
    hasEdge (es,(i,h)) = true ↔ (i,h) ∈ es := by
  simp only [hasEdge,List.any_map,List.any_eq_true,id_eq,Function.comp_def,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,hp,ha,hb⟩
    change a = i at ha
    change b = h at hb
    simpa only [ha,hb] using hp
  · intro hm
    exact ⟨(i,h),hm,rfl,rfl⟩

abbrev ExpandInput := (List ℕ × List ℕ) × Table

def expanded (x : ExpandInput) : List Bool :=
  x.1.1.flatMap fun h => x.1.1.map fun i => hasEdge (graphPairs (x.1.2,x.2),(i,h))

@[fun_prop] theorem expanded_poly : Poly expanded := by
  unfold expanded
  apply Poly.list_flatMap
  · apply Poly.list_map <;> fun_prop
  · fun_prop

theorem graphPairs_view {n : ℕ} (a : Fin n → ℕ) (G : SparseGraph.Graph n n) (i h : ℕ) :
    (i,h) ∈ graphPairs (List.ofFn a, ListOperation.view G) ↔
      ∃ j k, a j=i ∧ a k=h ∧ k ∈ G j := by
  simp only [graphPairs, ListOperation.view, Gaussian.ListOperation.zip_ofFn,
    List.mem_flatMap, List.mem_ofFn, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,_,⟨hh,htrue⟩,he⟩
    simp only [Gaussian.ListOperation.zip_ofFn, List.mem_ofFn] at hh
    obtain ⟨k,rfl⟩ := hh
    exact ⟨j,k,congrArg Prod.fst he,congrArg Prod.snd he,of_decide_eq_true htrue⟩
  · rintro ⟨j,k,rfl,rfl,hk⟩
    refine ⟨_,⟨j,rfl⟩,(a k, decide (k ∈ G j)),⟨?_,decide_eq_true hk⟩,rfl⟩
    simp only [Gaussian.ListOperation.zip_ofFn,List.mem_ofFn]
    exact ⟨k,rfl⟩

theorem expanded_view {F : Type*} [DecidableEq F] {Δ n : ℕ}
    (all : List (Copy F Δ)) (rank : Copy F Δ ↪ ℕ) {A : Finset (Copy F Δ)}
    (e : Fin n ≃ ↥A) (g : SparseGraph.Graph n n) :
    expanded ((all.map rank, List.ofFn (fun j => rank (e j).val)),ListOperation.view g) =
      all.flatMap (fun h => all.map (fun i => decide ((i,h) ∈ physicalEdges e g))) := by
  simp only [expanded,List.flatMap_map,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro h _
  apply List.map_congr_left
  intro i _
  apply Bool.eq_iff_iff.mpr
  rw [hasEdge_true, graphPairs_view,decide_eq_true_eq]
  constructor
  · rintro ⟨j,k,hj,hk,hm⟩
    have ji := rank.injective hj
    have kh := rank.injective hk
    simpa only [← ji,← kh] using (physicalEdges_mem e g j k).mpr hm
  · intro hm
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hm
    obtain ⟨k,hk,he⟩ := mem_image.mp hj
    exact ⟨j,k,congrArg rank (congrArg Prod.fst he),congrArg rank (congrArg Prod.snd he),hk⟩

#print axioms expanded_poly
#print axioms expanded_view
end KMeansPhysicalCopies.GraphOutput
