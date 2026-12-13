import ClippedRadius
import FiniteSupport

/-! The finite physical graph law (pair moments across targets) and the
conditional raw Bernoulli laws (fourth moments within a round type). -/
namespace KMeansRounding
open KMeansSupport KMeansTargetLaw
open scoped BigOperators Classical
noncomputable section

private def coin (i : X) (p : ℚ) : Law (Finset X) := [(p,{i}),(1-p,∅)]

private def coinBlock (p : X → ℚ) (i : X) : Block X := ({i},coin i (p i))

private theorem coin_domain (xs : List X) (p : X → ℚ) :
    domain (xs.map (coinBlock p))=xs.toFinset := by
  induction xs with
  | nil => simp [domain]
  | cons a xs ih => ext x; simp [domain,coinBlock,ih]

/-- At most (1+n)^4+1 rationally weighted raw proposal patterns suffice.
Arbitrary rational probabilities, including zero and one, are allowed.
All squarefree moments through degree four equal the independent moments. -/
theorem conditional_proposals (F : Finset X) (p : X → ℚ) (range : ∀ i ∈ F, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ M : Law (Finset X), M.length ≤ (1+F.card)^4+1 ∧ IsLaw M ∧
      (∀ a ∈ M, a.2 ⊆ F) ∧ ∀ H ⊆ F, H.card ≤ 4 → mean M (hit H)=∏ i ∈ H, p i := by
  let bs := F.toList.map (coinBlock p)
  have dom : domain bs=F := (coin_domain F.toList p).trans F.toList_toFinset
  have dis : bs.Pairwise (fun a b => Disjoint a.1 b.1) := by
    apply List.pairwise_map.mpr
    exact (F.nodup_toList).imp (fun h => by simpa [coinBlock] using h)
  have local_ok b (hb : b ∈ bs) : IsLaw b.2 ∧ ∀ a ∈ b.2, a.2 ⊆ b.1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    obtain ⟨p0,p1⟩ := range i (Finset.mem_toList.mp hi)
    simp [coinBlock,coin,IsLaw,p0,sub_nonneg.mpr p1]
  obtain ⟨M,sz,vm,states,moments⟩ := compress_blocks bs 4 dis local_ok
  have sub {cs : List (Block X)} {s : Finset X} (hh : reachable cs s)
      (allowed : ∀ b ∈ cs, ∀ a ∈ b.2, a.2 ⊆ b.1) : s ⊆ domain cs := by
    induction cs generalizing s with
    | nil => exact (show s=∅ from hh) ▸ Finset.empty_subset _
    | cons b cs ih =>
      obtain ⟨a,ha,t,tt,rfl⟩ := hh
      exact Finset.union_subset_union (allowed b (List.mem_cons_self ..) _ ha)
        (ih tt (fun c hc => allowed c (List.mem_cons_of_mem _ hc)))
  refine ⟨M,dom ▸ sz,vm,fun a ha => dom ▸ sub (states a ha) (fun b hb => (local_ok _ hb).2),?_⟩
  intro H hf hc
  rw [moments H (dom ▸ hf) hc]
  have eval i : mean (coin i (p i)) (hit (H ∩ {i}))=if i ∈ H then p i else 1 := by
    by_cases h : i ∈ H
    · simp [coin,mean,hit,Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr h),h]
    · have eq : H ∩ {i}=∅ := by ext x; simp; rintro _ rfl; contradiction
      simp [coin,mean,hit,eq,h]
  change ((F.toList.map (coinBlock p)).map _).prod=_
  rw [List.map_map,Finset.prod_map_toList]
  change (∏ i ∈ F, mean (coin i (p i)) (hit (H ∩ {i})))=_
  simp_rw [eval]
  rw [← Finset.prod_filter,show F.filter (· ∈ H) = H by ext i; simp; exact fun h => hf h]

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

/-- A graph with one valid sampled subset for each target, represented by
the union of tagged local choices. Degree-one and two moments equal the
independent-target product, including targets with zero-radius ties. -/
theorem graph_distribution (T : Finset I) (F : Finset J) (own : I → Finset J) (d : I → J → ℚ)
    (τ : ℚ) (k : ℕ) (ht : 0<τ) (hT : τ ≤ 1/2) (hk : k ≤ F.card)
    (distances : ∀ i ∈ T, ∀ h ∈ F, 0 ≤ d i h)
    (groups : ∀ i ∈ T, own i ⊆ F.filter (fun h => d i h=0) ∧ (own i).card ≤ k) :
    let L := fun i => targetLaw F k (targetNode F (own i) (d i) τ k).2
    let bs := T.toList.map (edgeBlock F L)
    ∃ M : Law (Finset (I × J)), M.length ≤ (1+T.card*F.card)^2+1 ∧ IsLaw M ∧
      (∀ s ∈ M, reachable bs s.2) ∧
      ∀ H ⊆ T ×ˢ F, H.card ≤ 2 →
        mean M (hit H)=∏ i ∈ T, mean (L i) (hit (requested F H i)) := by
  let L := fun i => targetLaw F k (targetNode F (own i) (d i) τ k).2
  let bs := T.toList.map (edgeBlock F L)
  have dom : domain bs=T ×ˢ F := by rw [show bs=T.toList.map (edgeBlock F L) by rfl,edge_domain,T.toList_toFinset]
  have dis : bs.Pairwise (fun a b => Disjoint a.1 b.1) := by
    apply List.pairwise_map.mpr
    apply T.nodup_toList.imp
    intro i j ne
    apply Finset.disjoint_left.mpr
    intro e h h'
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp h'
    exact ne (congrArg Prod.fst eq.symm)
  have valid b (hb : b ∈ bs) : IsLaw b.2 ∧ ∀ a ∈ b.2, a.2 ⊆ b.1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    have mem := Finset.mem_toList.mp hi
    obtain ⟨_,mass,ok,_⟩ := physical_target_law F (own i) (d i) τ k (distances i mem) ht hT hk
      (groups i mem).1 (groups i mem).2
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a ha
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
      exact (ok s hs).1.le
    · simpa only [edgeBlock,List.map_map,Function.comp_def] using mass
    · intro a ha
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
      exact Finset.image_subset_image (ok s hs).2.2.1
  obtain ⟨M,sz,vm,states,mom⟩ := compress_blocks bs 2 dis valid
  refine ⟨M,by simpa [dom] using sz,vm,states,?_⟩
  intro H sub small
  rw [mom H (dom ▸ sub) small]
  simp only [bs,ideal,List.map_map,Finset.prod_map_toList,Function.comp_def]
  apply Finset.prod_congr rfl
  intro i _
  convert local_hit F L H i using 3
  ext e
  simp [edgeBlock]

#print axioms conditional_proposals
#print axioms graph_distribution
end
end KMeansRounding
