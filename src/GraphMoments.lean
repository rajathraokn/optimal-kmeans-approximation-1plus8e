import RoundingLaws

/-! First and cross-target second moments for physical graph edges, and
the diagonal correction in the averaged generator before (21). -/
namespace KMeansRounding
open KMeansSupport KMeansTargetLaw
open scoped BigOperators Classical
noncomputable section

private theorem target_unit (F : Finset J) (k : ℕ) (q : J → ℚ) (i : J)
    (inc : ((targetLaw F k q).map (fun p => if i ∈ p.2 then p.1 else 0)).sum=q i) :
    mean (targetLaw F k q) (hit {i})=q i := by
  unfold mean
  convert inc using 2
  apply List.map_congr_left; intro p _
  by_cases h : i ∈ p.2 <;> simp [hit,h]

private theorem hit_empty (L : Law (Finset J)) (v : IsLaw L) : mean L (hit ∅)=1 := by
  have e : hit (∅ : Finset J) = fun _ => 1 := funext fun S => by simp [hit]
  rw [e]; exact mean_one L v

/-- Evaluate the singleton and cross-target marginals of any graph law whose
degree-two events agree with the independent incoming-edge laws. -/
theorem edge_moments_of_product (T : Finset I) (F : Finset J) (L : I → Law (Finset J))
    (q : I → J → ℚ) (M : Law (Finset (I × J)))
    (mom : ∀ H ⊆ T ×ˢ F, H.card ≤ 2 → mean M (hit H)=∏ i ∈ T, mean (L i) (hit (requested F H i)))
    (one : ∀ i ∈ T, ∀ h ∈ F, mean (L i) (hit {h})=q i h)
    (empty : ∀ i ∈ T, mean (L i) (hit ∅)=1) :
    (∀ i ∈ T, ∀ h ∈ F, mean M (hit {(i,h)})=q i h) ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ h ∈ F, ∀ g ∈ F,
      mean M (hit {(i,h),(j,g)})=q i h*q j g := by
  constructor
  · intro i hi h hf
    let H : Finset (I × J) := {(i,h)}
    rw [mom H (Finset.singleton_subset_iff.mpr (Finset.mem_product.mpr ⟨hi,hf⟩)) (by simp [H])]
    have at_i : requested F H i={h} := by ext a; simp [requested,H]; aesop
    rw [Finset.prod_eq_single_of_mem i hi,at_i]
    · exact one i hi h hf
    · intro v hv ne
      have miss : requested F H v=∅ := by ext a; simp [requested,H,ne]
      rw [miss]; exact empty v hv
  · intro i hi j hj ne h hf g hg
    let H : Finset (I × J) := {(i,h),(j,g)}
    have subset : H ⊆ T ×ˢ F := Finset.insert_subset (Finset.mem_product.mpr ⟨hi,hf⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_product.mpr ⟨hj,hg⟩))
    have tags : (i,h) ≠ (j,g) := fun eq => ne (congrArg Prod.fst eq)
    rw [mom H subset (by simp [H,tags])]
    have at_i : requested F H i={h} := by ext a; simp [requested,H,ne]; aesop
    have at_j : requested F H j={g} := by ext a; simp [requested,H,ne.symm]; aesop
    rw [← Finset.mul_prod_erase _ _ hi,at_i,one i hi h hf]
    have hm : j ∈ T.erase i := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
    rw [Finset.prod_eq_single_of_mem j hm,at_j,one j hj g hg]
    intro t ht tj
    have ti := (Finset.mem_erase.mp ht).1
    have miss : requested F H t=∅ := by ext a; simp [requested,H,ti,tj]
    rw [miss]; exact empty _ (Finset.mem_erase.mp ht).2

/-- On one graph distribution the edge mass is the clipped probability
and two specified edges at different targets have exactly the product
mass. Edges into one target can be correlated. -/
theorem graph_edge_moments (T : Finset I) (F : Finset J) (own : I → Finset J) (d : I → J → ℚ)
    (τ : ℚ) (k : ℕ) (ht : 0<τ) (hT : τ ≤ 1/2) (hk : k ≤ F.card)
    (distances : ∀ i ∈ T, ∀ h ∈ F, 0 ≤ d i h)
    (groups : ∀ i ∈ T, own i ⊆ F.filter (fun h => d i h=0) ∧ (own i).card ≤ k) :
    let q := fun i => (targetNode F (own i) (d i) τ k).2
    let L := fun i => targetLaw F k (q i)
    ∃ M : Law (Finset (I × J)), M.length ≤ (1+T.card*F.card)^2+1 ∧ IsLaw M ∧
      (∀ s ∈ M, reachable (T.toList.map (edgeBlock F L)) s.2) ∧
      (∀ i ∈ T, ∀ h ∈ F, mean M (hit {(i,h)})=q i h) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ h ∈ F, ∀ g ∈ F,
        mean M (hit {(i,h),(j,g)})=q i h*q j g := by
  let q := fun i => (targetNode F (own i) (d i) τ k).2
  let L := fun i => targetLaw F k (q i)
  obtain ⟨M,sz,vm,states,mom⟩ := graph_distribution T F own d τ k ht hT hk distances groups
  have one i (hi : i ∈ T) h (hf : h ∈ F) : mean (L i) (hit {h})=q i h := by
    obtain ⟨_,_,_,marg⟩ := physical_target_law F (own i) (d i) τ k (distances i hi) ht hT hk
      (groups i hi).1 (groups i hi).2
    exact target_unit _ _ _ _ (marg h hf)
  have empty i (hi : i ∈ T) : mean (L i) (hit ∅)=1 := by
    obtain ⟨_,mass,ok,_⟩ := physical_target_law F (own i) (d i) τ k (distances i hi) ht hT hk
      (groups i hi).1 (groups i hi).2
    exact hit_empty _ ⟨fun p hp => (ok p hp).1.le,mass⟩
  exact ⟨M,sz,vm,states,edge_moments_of_product T F L q M mom one empty⟩

private theorem hits_mul [DecidableEq Z] {a b : Z} (s : Finset Z) : hit {a} s*hit {b} s=hit {a,b} s := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp [hit,Finset.insert_subset_iff,ha,hb]

def erasedMass (S : Finset I) (g : ℚ) (h : J) (s : Finset (I × J)) :=
  ∑ i ∈ S, g*hit {(i,h)} s

def erasedCost (S : Finset I) (g : ℚ) (c : I → ℚ) (h : J) (s : Finset (I × J)) :=
  ∑ i ∈ S, (g*c i)*hit {(i,h)} s

/-- At one source the entire discrepancy from the independent expansion
is the explicit diagonal term q(1-q). -/
theorem diagonal_identity (M : Law (Finset (I × J))) (S : Finset I) (h : J)
    (g : ℚ) (c q : I → ℚ) (one : ∀ i ∈ S, mean M (hit {(i,h)})=q i)
    (two : ∀ i ∈ S, ∀ t ∈ S, i ≠ t → mean M (hit {(i,h),(t,h)})=q i*q t) :
    mean M (fun s => erasedMass S g h s*erasedCost S g c h s)=
      (∑ i ∈ S, ∑ t ∈ S, g^2*c t*q i*q t) + ∑ t ∈ S, g^2*c t*q t*(1-q t) := by
  have expand (s : Finset (I × J)) :
      erasedMass S g h s*erasedCost S g c h s =
      ∑ i ∈ S, ∑ t ∈ S, (g^2*c t)*hit {(i,h),(t,h)} s := by
    dsimp [erasedMass,erasedCost]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
    rw [← hits_mul]; ring
  simp_rw [expand,mean_sum,mean_scale]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i hi
  have diag : ∑ t ∈ S, (if t=i then g^2*c i*q i*(1-q i) else 0)=g^2*c i*q i*(1-q i) := by simp [hi]
  rw [← diag,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t ht
  by_cases eq : i=t
  · subst t; simp [one i hi]; ring
  · rw [two i hi t ht eq,if_neg (Ne.symm eq)]; ring

/-- After weighting sources, the diagonal adds at most gV. The normalized
incoming mass is the only bound on external sources needed. -/
theorem graph_diagonal_bound (M : Law (Finset (I × J))) (S : Finset I) (E : Finset J)
    (g : ℚ) (c : I → ℚ) (q : I → J → ℚ) (hg : 0 ≤ g) (hc : ∀ i ∈ S, 0 ≤ c i)
    (mass : ∀ i ∈ S, ∑ h ∈ E, g*q i h ≤ 1)
    (one : ∀ h ∈ E, ∀ i ∈ S, mean M (hit {(i,h)})=q i h)
    (two : ∀ h ∈ E, ∀ i ∈ S, ∀ t ∈ S, i ≠ t → mean M (hit {(i,h),(t,h)})=q i h*q t h) :
    mean M (fun s => ∑ h ∈ E, g*(erasedMass S g h s*erasedCost S g c h s)) ≤
      (∑ i ∈ S, ∑ t ∈ S, g^2*c t*(∑ h ∈ E, g*q i h*q t h))+g*∑ i ∈ S, g*c i := by
  rw [mean_sum]
  simp_rw [mean_scale]
  have eq h (hh : h ∈ E) := diagonal_identity M S h g c (fun i => q i h) (one h hh) (two h hh)
  rw [Finset.sum_congr rfl (fun h hh => congrArg (g*·) (eq h hh))]
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (s:=E) (t:=S),Finset.sum_comm (s:=E) (t:=S)]
  apply add_le_add
  · apply Finset.sum_le_sum; intro i _
    rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro t _
    exact le_of_eq (Finset.sum_congr rfl (fun _ _ => by ring))
  · apply Finset.sum_le_sum; intro i hi
    have bound := mul_le_mul_of_nonneg_left (mass i hi) (mul_nonneg (sq_nonneg g) (hc i hi))
    calc
      _ ≤ ∑ h ∈ E, (g^2*c i)*(g*q i h) := by
        apply Finset.sum_le_sum; intro h _
        nlinarith only [mul_nonneg (mul_nonneg hg (mul_nonneg (sq_nonneg g) (hc i hi))) (sq_nonneg (q i h))]
      _ ≤ _ := by rw [← Finset.mul_sum]; nlinarith only [bound]

#print axioms graph_edge_moments
#print axioms graph_diagonal_bound
end
end KMeansRounding
