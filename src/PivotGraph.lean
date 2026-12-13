import PivotTarget
import PivotBlocks
import PivotRadius
import GraphMoments
import Copies

namespace KMeansPivot
open KMeansSupport KMeansRounding KMeansPhysicalCopies
open private KMeansRounding.edge_domain KMeansRounding.local_hit from RoundingLaws
open private KMeansPhysicalCopies.atom_slices from Copies
variable {I J : Type*}

def tagRow (i : I) (s : Finset J) : Finset (I × J) :=
  s.map ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩

private theorem tagRow_eq (i : I) (s : Finset J) : tagRow i s = tag i s := by
  ext x
  simp only [tagRow,tag,Finset.mem_map,Finset.mem_image]; exact Iff.rfl

def rowBlock (F : Finset J) (L : I → Law (Finset J)) (i : I) : Block (I × J) :=
  (tagRow i F,(L i).map (fun a => (a.1,tagRow i a.2)))

private theorem rowBlock_eq (F : Finset J) (L : I → Law (Finset J)) :
    rowBlock F L = edgeBlock F L := by
  funext i
  simp only [rowBlock,tagRow_eq,edgeBlock]

variable [LinearOrder I] [LinearOrder J] [LinearOrder (I × J)]

/-- Joint graph law from incoming-edge laws at each target. Only two
coordinates per event need to be retained by the compression routine. -/
def jointGraph (T : Finset I) (F : Finset J) (L : I → Law (Finset J))
    (ok : ∀ i ∈ T, IsLaw (L i) ∧ ∀ a ∈ L i, a.2 ⊆ F) :
    {M : Law (Finset (I × J)) // M.length ≤ (1+T.card*F.card)^2+1 ∧ IsLaw M ∧
      (∀ a ∈ M, reachable ((T.sort (· ≤ ·)).map (edgeBlock F L)) a.2) ∧
      ∀ H ⊆ T ×ˢ F, H.card ≤ 2 → mean M (hit H) = ∏ i ∈ T, mean (L i) (hit (requested F H i))} := by
  let xs := T.sort (· ≤ ·)
  let bs := xs.map (rowBlock F L)
  have old : bs = xs.map (edgeBlock F L) := by simp [bs,rowBlock_eq]
  have dom : domain bs = T ×ˢ F := by rw [old,KMeansRounding.edge_domain,Finset.sort_toFinset]
  have dis : bs.Pairwise (fun a b => Disjoint a.1 b.1) := by
    letI : DecidableEq I := fun a b => Classical.propDecidable (a=b)
    letI : DecidableEq J := fun a b => Classical.propDecidable (a=b)
    rw [old]
    apply List.pairwise_map.mpr
    apply (Finset.sort_nodup _ _).imp
    intro i j ne
    apply Finset.disjoint_left.mpr
    intro e h h'
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp h'
    exact ne (congrArg Prod.fst eq.symm)
  have valid b (hb : b ∈ bs) : IsLaw b.2 ∧ ∀ a ∈ b.2, a.2 ⊆ b.1 := by
    letI : DecidableEq I := fun a b => Classical.propDecidable (a=b)
    letI : DecidableEq J := fun a b => Classical.propDecidable (a=b)
    rw [old] at hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    obtain ⟨⟨pos,mass⟩,sub⟩ := ok i ((Finset.mem_sort _).mp hi)
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a ha
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
      exact pos s hs
    · simpa only [edgeBlock,List.map_map,Function.comp_def] using mass
    · intro a ha
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
      exact Finset.image_subset_image (sub s hs)
  let out := compressBlocks bs 2 dis valid
  refine ⟨out.val,by simpa [dom] using out.property.1,out.property.2.1,old ▸ out.property.2.2.1,?_⟩
  intro H ht hc
  rw [out.property.2.2.2 H (dom ▸ ht) hc,old]
  simp only [ideal,List.map_map,Function.comp_def]
  rw [← Finset.sort_toFinset T (· ≤ ·), List.prod_toFinset _ (Finset.sort_nodup _ _)]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  convert KMeansRounding.local_hit F L H i using 3
  ext e
  simp [edgeBlock]

/-- Compute a sparse graph with a specified degree at each target. -/
def graph (T : Finset I) (F : Finset J) (k : ℕ) (q : I → J → ℚ)
    (bounds : ∀ i ∈ T, ∀ h ∈ F, 0 ≤ q i h ∧ q i h ≤ 1) (total : ∀ i ∈ T, ∑ h ∈ F, q i h=k) :=
  jointGraph T F (fun i => target F k (q i)) (by
    intro i hi
    obtain ⟨_,mass,ok,_⟩ := target_spec F k (q i) (bounds i hi) (total i hi)
    exact ⟨⟨fun a ha => (ok a ha).1.le,mass⟩,fun a ha => (ok a ha).2.1⟩)

private theorem entry_positive (M : Law (Finset J)) (q : J → ℚ) (j : J)
    (pos : ∀ a ∈ M, 0 < a.1) (inc : (M.map (fun a => if j ∈ a.2 then a.1 else 0)).sum=q j)
    (row : ℚ × Finset J) (hr : row ∈ M) (hj : j ∈ row.2) : 0 < q j := by
  let f (a : ℚ × Finset J) := if j ∈ a.2 then a.1 else 0
  have nn (v : ℚ) (hv : v ∈ M.map f) : 0 ≤ v := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    by_cases h : j ∈ a.2 <;> simp [f,h,(pos a ha).le]
  have low := List.single_le_sum nn (f row) (List.mem_map_of_mem (f:=f) hr)
  change f row ≤ (List.map f M).sum at low
  rw [show f row = row.1 from if_pos hj,show (List.map f M).sum=q j from inc] at low
  exact (pos row hr).trans_le low

theorem graph_spec (T : Finset I) (F : Finset J) (k : ℕ) (q : I → J → ℚ)
    (bounds : ∀ i ∈ T, ∀ h ∈ F, 0 ≤ q i h ∧ q i h ≤ 1) (total : ∀ i ∈ T, ∑ h ∈ F, q i h=k) :
    let M := (graph T F k q bounds total).val
    IsLaw M ∧ M.length ≤ (1+T.card*F.card)^2+1 ∧
    (∀ a ∈ M, a.2 ⊆ T ×ˢ F ∧ ∀ i ∈ T, (inbound F a.2 i).card=k ∧
      (∀ h ∈ F, q i h=1 → h ∈ inbound F a.2 i) ∧ (∀ h ∈ inbound F a.2 i, 0 < q i h)) ∧
    (∀ i ∈ T, ∀ h ∈ F, mean M (hit {(i,h)}) = q i h) ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ h ∈ F, ∀ g ∈ F, mean M (hit {(i,h),(j,g)}) = q i h*q j g := by
  let out := graph T F k q bounds total
  let L := fun i => target F k (q i)
  have cert i (hi : i ∈ T) := target_spec F k (q i) (bounds i hi) (total i hi)
  have one i (hi : i ∈ T) h (hf : h ∈ F) : mean (L i) (hit {h})=q i h := by
    unfold mean
    convert (cert i hi).2.2.2 h hf using 2
    apply List.map_congr_left
    intro p _
    by_cases h : h ∈ p.2 <;> simp [hit,h]
  have empty i (hi : i ∈ T) : mean (L i) (hit ∅)=1 := by
    have e : (hit ∅ : Finset J → ℚ) = fun _ => 1 := funext fun S => by simp [hit]
    rw [e]; exact
      mean_one (L i) ⟨fun a ha => ((cert i hi).2.2.1 a ha).1.le,(cert i hi).2.1⟩
  obtain ⟨first,pair⟩ := edge_moments_of_product T F L q out.val out.property.2.2.2 one empty
  refine ⟨out.property.2.1,out.property.1,?_,first,?_⟩
  · intro a ha
    obtain ⟨sub,rows⟩ := KMeansPhysicalCopies.atom_slices (T.sort (· ≤ ·)) F L (Finset.sort_nodup _ _)
      (fun i hi b hb => ((cert i ((Finset.mem_sort _).mp hi)).2.2.1 b hb).2.1) a.2 (out.property.2.2.1 a ha)
    refine ⟨by simpa using sub,?_⟩
    intro i hi
    obtain ⟨row,hr,eq⟩ := rows i ((Finset.mem_sort _).mpr hi)
    rw [eq]
    obtain ⟨_,subF,count,certain⟩ := (cert i hi).2.2.1 row hr
    refine ⟨count,certain,?_⟩
    intro h hh
    exact entry_positive (L i) (q i) h (fun a ha => ((cert i hi).2.2.1 a ha).1)
      ((cert i hi).2.2.2 h (subF hh)) row hr hh
  · intro i hi j hj ne h hh g hg
    convert pair i hi j hj ne h hh g hg using 3
    ext x
    simp

#print axioms graph_spec
end KMeansPivot
