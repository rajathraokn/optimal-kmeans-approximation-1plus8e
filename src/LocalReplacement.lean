import SparseRestriction

/-! Local replacement in Algorithm 7 of Byrka et al., Appendix A.
We fix ξ = 1/3 and δ = 1/12, so the outside squared-cost multiplier
is 25/9. A nonempty reference set may have cost zero. -/
namespace KMeansBudget
open scoped BigOperators Classical
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

theorem nearest_mem (O : Finset X) (hO : O.Nonempty) (x : X) : nearest O hO x ∈ O :=
  (O.exists_min_image (dist x) hO).choose_spec.1

theorem radius_le (O : Finset X) (hO : O.Nonempty) (x f : X) (hf : f ∈ O) :
    radius O hO x ≤ dist x f := (O.exists_min_image (dist x) hO).choose_spec.2 f hf

theorem radius_antitone {S T : Finset X} (h : S ⊆ T) (hS : S.Nonempty) (x : X) :
    radius T (hS.mono h) x ≤ radius S hS x :=
  radius_le _ _ _ _ (h (nearest_mem S hS x))

/-- Padding a nonempty solution to exactly k can only lower squared cost. -/
theorem pad_exact (C F S : Finset X) (hS : S.Nonempty) (hSF : S ⊆ F)
    (k : ℕ) (hSk : S.card ≤ k) (hkF : k ≤ F.card) :
    ∃ T ⊆ F, ∃ hT : T.Nonempty, T.card = k ∧ squaredCost C T hT ≤ squaredCost C S hS := by
  obtain ⟨T,sub,subF,card⟩ := Finset.exists_subsuperset_card_eq hSF hSk hkF
  exact ⟨T,subF,hS.mono sub,card,Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ dist_nonneg (radius_antitone sub hS j) 2⟩

def closeFacilities (F : Finset X) (L : X → ℝ) (i : X) :=
  F.filter (fun f => 12*dist i f < L i)

def withCenter (V : Finset X) (f : X) : Finset X := by classical exact insert f V

omit [PseudoMetricSpace X] in
private theorem center_mem (V : Finset X) (f : X) : f ∈ withCenter V f := by
  classical exact Finset.mem_insert_self _ _

def localCost (C V : Finset X) (L : X → ℝ) (i f : X) :=
  squaredCost (clientsNear C i (L i)) (withCenter V f) ⟨f,center_mem V f⟩

/-- This selection depends only on the candidate group and the enumerated V.
It is also defined when V is empty. -/
def localChoice (C F V : Finset X) (L : X → ℝ) (i : X) : X := by
  classical
  exact if h : (closeFacilities F L i).Nonempty then
    ((closeFacilities F L i).exists_min_image (localCost C V L i) h).choose else i

theorem localChoice_spec (C F V : Finset X) (L : X → ℝ) (i f : X)
    (hf : f ∈ closeFacilities F L i) :
    localChoice C F V L i ∈ closeFacilities F L i ∧
    localCost C V L i (localChoice C F V L i) ≤ localCost C V L i f := by
  classical
  have hn : (closeFacilities F L i).Nonempty := ⟨f,hf⟩
  rw [localChoice, dif_pos hn]
  exact ⟨((closeFacilities F L i).exists_min_image (localCost C V L i) hn).choose_spec.1,
    ((closeFacilities F L i).exists_min_image (localCost C V L i) hn).choose_spec.2 f hf⟩

/-- The good enumerated pair from A.7. Every determined facility has a
distinct reference center. The actual Algorithm 7 local minimizers have
total squared cost at most 25/9 times reference cost. -/
theorem replacement_candidate_using (C F O D : Finset X) (hO : O.Nonempty) (hOF : O ⊆ F)
    (L : X → ℝ) (separated : ∀ i ∈ D, ∀ h ∈ D, i ≠ h → L i ≤ dist i h)
    (determined : ∀ i ∈ D, 12*radius O hO i < L i)
    (choose : Finset X → X → X)
    (minimizes : ∀ V i f, f ∈ closeFacilities F L i → choose V i ∈ closeFacilities F L i ∧
      localCost C V L i (choose V i) ≤ localCost C V L i f) :
    let ref := nearest O hO
    let V := O \ D.image ref
    let S := V ∪ D.image (choose V)
    D.card+V.card = O.card ∧ S ⊆ F ∧ S.card ≤ O.card ∧
      ∃ hS : S.Nonempty, squaredCost C S hS ≤ 25/9*squaredCost C O hO := by
  classical
  let ref := nearest O hO
  let V := O \ D.image ref
  let pick := choose V
  let S := V ∪ D.image pick
  let balls := fun i => clientsNear C i (L i)
  change D.card+V.card = O.card ∧ S ⊆ F ∧ S.card ≤ O.card ∧ _
  have small i (hi : i ∈ D) : 12*dist i (ref i) < L i := determined i hi
  have nearF i (hi : i ∈ D) : ref i ∈ closeFacilities F L i :=
    Finset.mem_filter.mpr ⟨hOF (nearest_mem O hO i), small i hi⟩
  have pickF i (hi : i ∈ D) := (minimizes V i _ (nearF i hi)).1
  have pickSmall i (hi : i ∈ D) : 12*dist i (pick i) < L i := (Finset.mem_filter.mp (pickF i hi)).2
  have sp i (hi : i ∈ D) h (hh : h ∈ D) (hne : i ≠ h) :
      L i ≤ dist i h ∧ L h ≤ dist i h :=
    ⟨separated i hi h hh hne, by simpa [dist_comm h i] using separated h hh i hi hne.symm⟩
  have inj : Set.InjOn ref D := by
    intro i hi h hh eq
    by_contra ne
    obtain ⟨p,q⟩ := sp i hi h hh ne
    have tr := dist_triangle i (ref i) h
    rw [eq,dist_comm (ref h) h] at tr
    have lo := small i hi
    rw [eq] at lo
    linarith [small h hh, dist_nonneg (x := i) (y := h)]
  have im : D.image ref ⊆ O := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact nearest_mem O hO i
  have count : D.card+V.card=O.card := by
    have h := Finset.card_sdiff_add_card_eq_card im
    rw [Finset.card_image_iff.mpr inj] at h
    exact (Nat.add_comm ..).trans h
  have SF : S ⊆ F := by
    intro f hf
    rcases Finset.mem_union.mp hf with v | d
    · exact hOF (Finset.mem_sdiff.mp v).1
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp d
      exact (Finset.mem_filter.mp (pickF i hi)).1
  have card : S.card ≤ O.card := by
    have hu := Finset.card_union_le V (D.image pick)
    have hd := Finset.card_image_le (s := D) (f := pick)
    dsimp [S]; omega
  have splitRef j : ref j ∈ V ∨ ∃ i ∈ D, ref i = ref j := by
    by_cases h : ref j ∈ D.image ref
    · exact Or.inr (Finset.mem_image.mp h)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨nearest_mem O hO j,h⟩)
  have pickS i (hi : i ∈ D) : pick i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  let o := hO.choose
  have nonempty : S.Nonempty := by
    rcases splitRef o with h | ⟨i,hi,_⟩
    · exact ⟨_, Finset.mem_union_left _ h⟩
    · exact ⟨_,pickS i hi⟩
  refine ⟨count,SF,card,nonempty,?_⟩
  have ballDist i j (hj : j ∈ balls i) : dist i j < L i/3 := (Finset.mem_filter.mp hj).2
  have disjoint : (↑D : Set X).PairwiseDisjoint balls := by
    intro i hi h hh ne
    apply Finset.disjoint_left.mpr
    intro j hji hjh
    obtain ⟨p,q⟩ := sp i hi h hh ne
    have tr := dist_triangle i j h
    rw [dist_comm j h] at tr
    linarith [ballDist _ _ hji,ballDist _ _ hjh,dist_nonneg (x := i) (y := h)]
  have nearRef i (hi : i ∈ D) j (hj : j ∈ balls i) : ref j ∈ withCenter V (ref i) := by
    rcases splitRef j with h | ⟨g,hg,e⟩
    · exact Finset.mem_insert_of_mem h
    · by_cases eq : i = g
      · subst g; rw [← e]; exact center_mem _ _
      · exfalso
        obtain ⟨p,q⟩ := sp i hi g hg eq
        have tri := dist_triangle i j g
        have tri' := dist_triangle j (ref g) g
        rw [dist_comm (ref g) g] at tri'
        have near := radius_le O hO j (ref i) (nearest_mem O hO i)
        change dist j (ref j) ≤ dist j (ref i) at near
        rw [← e] at near
        have bound := dist_triangle j i (ref i)
        rw [dist_comm j i] at bound
        linarith [ballDist _ _ hj,small i hi,small g hg,dist_nonneg (x := i) (y := g)]
  have inside i (hi : i ∈ D) :
      squaredCost (balls i) S nonempty ≤ squaredCost (balls i) O hO := by
    calc
      _ ≤ localCost C V L i (pick i) := by
        apply Finset.sum_le_sum
        intro j _
        apply pow_le_pow_left₀ dist_nonneg
        apply radius_antitone
        exact Finset.insert_subset (pickS i hi) Finset.subset_union_left
      _ ≤ localCost C V L i (ref i) := (minimizes V i _ (nearF i hi)).2
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ dist_nonneg (radius_le _ _ _ _ (nearRef i hi j hj)) 2
  let U := D.biUnion balls
  have sub : U ⊆ C := by
    intro j hj
    obtain ⟨i,_,m⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp m).1
  have interior : squaredCost U S nonempty ≤ squaredCost U O hO := by
    simpa only [squaredCost, U,Finset.sum_biUnion disjoint] using Finset.sum_le_sum inside
  have exterior j (hj : j ∈ C \ U) : radius S nonempty j ^ 2 ≤ 25/9*radius O hO j ^ 2 := by
    obtain ⟨hjC,hjU⟩ := Finset.mem_sdiff.mp hj
    suffices h : radius S nonempty j ≤ (5/3)*radius O hO j by
      have hh := pow_le_pow_left₀ (show 0 ≤ radius S nonempty j from dist_nonneg) h 2
      nlinarith only [hh]
    rcases splitRef j with h | ⟨i,hi,e⟩
    · have h' := radius_le S nonempty j _ (Finset.mem_union_left _ h)
      change radius S nonempty j ≤ radius O hO j at h'
      linarith [show 0 ≤ radius O hO j from dist_nonneg]
    · have hji : L i/3 ≤ dist i j := by
        apply le_of_not_gt
        intro hjclose
        exact hjU (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hjC,hjclose⟩⟩)
      have bound := (radius_le S nonempty j _ (pickS i hi)).trans (dist_triangle j i (pick i))
      have tri := dist_triangle i (ref i) j
      rw [dist_comm (ref i) j] at tri
      change radius S nonempty j ≤ 5/3*dist j (ref j)
      rw [← e]
      rw [dist_comm j i] at bound
      linarith [small i hi,pickSmall i hi]
  have outer := Finset.sum_le_sum exterior
  rw [← Finset.mul_sum] at outer
  have nonneg : 0 ≤ squaredCost U O hO := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eqS := Finset.sum_sdiff (f := fun j => radius S nonempty j ^ 2) sub
  have eqO := Finset.sum_sdiff (f := fun j => radius O hO j ^ 2) sub
  change squaredCost C S nonempty ≤ 25/9*squaredCost C O hO
  unfold squaredCost at *
  linarith only [outer,nonneg,interior,eqS,eqO]

theorem replacement_candidate (C F O D : Finset X) (hO : O.Nonempty) (hOF : O ⊆ F)
    (L : X → ℝ) (separated : ∀ i ∈ D, ∀ h ∈ D, i ≠ h → L i ≤ dist i h)
    (determined : ∀ i ∈ D, 12*radius O hO i < L i) :
    let ref := nearest O hO
    let V := O \ D.image ref
    let S := V ∪ D.image (localChoice C F V L)
    D.card+V.card = O.card ∧ S ⊆ F ∧ S.card ≤ O.card ∧
      ∃ hS : S.Nonempty, squaredCost C S hS ≤ 25/9*squaredCost C O hO := by
  exact replacement_candidate_using C F O D hO hOF L separated determined
    (fun V => localChoice C F V L) (fun V => localChoice_spec C F V L)

#print axioms pad_exact
#print axioms replacement_candidate
end
end KMeansBudget
