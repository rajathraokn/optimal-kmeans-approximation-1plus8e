import ClippedRadius
import FiniteSupport

/-! The finite physical graph law (pair moments across targets) and the
conditional raw Bernoulli laws (fourth moments within a round type). -/
namespace KMeansRounding
open KMeansSupport KMeansTargetLaw
open scoped BigOperators Classical
noncomputable section

def tag (i : I) (S : Finset J) := S.image (fun h => (i,h))

def edgeBlock (F : Finset J) (L : I → Law (Finset J)) (i : I) : Block (I × J) :=
  (tag i F,(L i).map (fun p => (p.1,tag i p.2)))

private theorem edge_domain (F : Finset J) (L : I → Law (Finset J)) (xs : List I) :
    domain (xs.map (edgeBlock F L))=xs.toFinset ×ˢ F := by
  induction xs with
  | nil => simp [domain]
  | cons i xs ih =>
    simp only [List.map_cons,domain,edgeBlock,List.toFinset_cons]
    rw [ih]
    ext ⟨j,h⟩
    simp [tag,Finset.mem_product,or_and_right,eq_comm,and_comm]
    tauto

def requested (F : Finset J) (H : Finset (I × J)) (i : I) :=
  F.filter (fun j => (i,j) ∈ H)

private theorem local_hit (F : Finset J) (L : I → Law (Finset J)) (H : Finset (I × J)) (i : I) :
    mean (edgeBlock F L i).2 (hit (H ∩ tag i F)) = mean (L i) (hit (requested F H i)) := by
  have eq (S : Finset J) : H ∩ tag i F ⊆ tag i S ↔ requested F H i ⊆ S := by
    constructor
    · intro sub j hj
      obtain ⟨jF,jH⟩ := Finset.mem_filter.mp hj
      have hh := sub (Finset.mem_inter.mpr ⟨jH,Finset.mem_image_of_mem (fun j => (i,j)) jF⟩)
      simpa [tag] using hh
    · intro sub e he
      obtain ⟨hm,ht⟩ := Finset.mem_inter.mp he
      obtain ⟨j,jF,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image_of_mem _ (sub (Finset.mem_filter.mpr ⟨jF,hm⟩))
  simp [edgeBlock,mean,List.map_map,Function.comp_def,hit,eq]

end
end KMeansRounding
