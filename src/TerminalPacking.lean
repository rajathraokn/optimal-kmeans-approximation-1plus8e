import SparseRestriction

/-! The global greedy terminal packing in (12). Client neighborhoods
that meet even one copy of an integral group are assigned to that group's
open center before packing the remaining neighborhoods. This separation
is needed for the copy-count bound. -/
namespace KMeansCompletion
open scoped BigOperators Classical
noncomputable section

/-- Process the surviving neighborhoods in order of increasing radius.
The finite output contains only disjoint neighborhoods and every skipped
one meets a chosen neighborhood of no greater radius. -/
theorem greedy_pack (C : Finset I) (copies : I → Finset A) (radius : I → ℝ)
    (nonempty : ∀ i ∈ C, (copies i).Nonempty) :
    ∃ D ⊆ C, (↑D : Set I).PairwiseDisjoint copies ∧
      ∀ j ∈ C, ∃ i ∈ D, radius i ≤ radius j ∧ ¬ Disjoint (copies i) (copies j) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with eq | hn
    · subst C; exact ⟨∅,Finset.Subset.rfl,by simp,by simp⟩
    obtain ⟨i,hi,small⟩ := C.exists_min_image radius hn
    let T := C.filter (fun j => Disjoint (copies i) (copies j))
    have less : T ⊂ C := Finset.filter_ssubset.mpr
      ⟨i,hi,fun hh => (nonempty i hi).ne_empty ((Finset.disjoint_self_iff_empty _).mp hh)⟩
    obtain ⟨D,sT,dis,cover⟩ := ih T less (fun j hj => nonempty j (Finset.mem_filter.mp hj).1)
    have sub : D ⊆ C := Finset.Subset.trans sT (Finset.filter_subset _ _)
    refine ⟨insert i D,Finset.insert_subset hi sub,?_,?_⟩
    · intro a ha b hb ne
      rcases Finset.mem_insert.mp ha with ai | ad <;> rcases Finset.mem_insert.mp hb with bi | bd
      · exact (ne (ai.trans bi.symm)).elim
      · rw [ai]; exact (Finset.mem_filter.mp (sT bd)).2
      · rw [bi]; exact (Finset.mem_filter.mp (sT ad)).2.symm
      · exact dis ad bd ne
    · intro j hj
      by_cases nd : Disjoint (copies i) (copies j)
      · obtain ⟨a,hal,rad,ovr⟩ := cover j (Finset.mem_filter.mpr ⟨hj,nd⟩)
        exact ⟨a,Finset.mem_insert_of_mem hal,rad,ovr⟩
      · exact ⟨i,Finset.mem_insert_self _ _,small j hj,nd⟩

/-- Counts both existing integral centers and newly opened centers against
one copy budget. The set C contains precisely the clients for which the
initial unit of original copies survives. -/
theorem complete_surviving {X : Type*} [PseudoMetricSpace X]
    (C : Finset I) (A : Finset Copy) (openGroups : Finset X)
    (client : I → X) (loc : Copy → X) (R : I → ℝ)
    (neighborhood : I → Finset Copy) (group : X → Finset Copy) (Δ : ℕ) (hΔ : 0 < Δ)
    (alive : ∀ j ∈ C, neighborhood j ⊆ A ∧ (neighborhood j).card=Δ)
    (near : ∀ j ∈ C, ∀ h ∈ neighborhood j, dist (client j) (loc h) ≤ R j)
    (integral : ∀ f ∈ openGroups, group f ⊆ A ∧ (group f).card=Δ ∧ ∀ h ∈ group f, loc h=f)
    (distinct : (↑openGroups : Set X).PairwiseDisjoint group) :
    ∃ S : Finset X, openGroups ⊆ S ∧ S ⊆ (A.image loc ∪ openGroups) ∧ S.card*Δ ≤ A.card ∧
      ∀ j ∈ C, ∃ f ∈ S, dist (client j) f ≤ 3*R j := by
  let G := openGroups.biUnion group
  let rest := C.filter (fun j => Disjoint (neighborhood j) G)
  have nonempty j (hj : j ∈ C) : (neighborhood j).Nonempty := Finset.card_pos.mp ((alive j hj).2 ▸ hΔ)
  obtain ⟨D,sub,dis,cover⟩ := greedy_pack rest neighborhood R
    (fun j hj => nonempty j (Finset.mem_filter.mp hj).1)
  have csub : D ⊆ C := Finset.Subset.trans sub (Finset.filter_subset _ _)
  let chosen (i : D) : X := loc (nonempty i.val (csub i.property)).choose
  have pm (i : D) : (nonempty i.val (csub i.property)).choose ∈ neighborhood i.val :=
    (nonempty i.val (csub i.property)).choose_spec
  let new := D.attach.image chosen
  let S := openGroups ∪ new
  have img : new ⊆ A.image loc := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_image_of_mem _ ((alive i.val (csub i.property)).1 (pm i))
  refine ⟨S,Finset.subset_union_left,Finset.union_subset Finset.subset_union_right
    (Finset.Subset.trans img Finset.subset_union_left),?_,?_⟩
  · have gcount : G.card=openGroups.card*Δ := by
      dsimp only [G]; rw [Finset.card_biUnion distinct, Finset.sum_congr rfl (fun f hf => (integral f hf).2.1)]
      simp
    let P := D.biUnion neighborhood
    have dcount : P.card=D.card*Δ := by
      dsimp only [P]; rw [Finset.card_biUnion dis,Finset.sum_congr rfl (fun i hi => (alive i (csub hi)).2)]
      simp
    have sep : Disjoint P G := by
      apply Finset.disjoint_left.mpr
      intro h hp
      obtain ⟨i,hi,m⟩ := Finset.mem_biUnion.mp hp
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp (sub hi)).2 m
    have both : P ∪ G ⊆ A := by
      apply Finset.union_subset
      · intro h hp
        obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hp
        exact (alive i (csub hi)).1 hm
      · intro h hg
        obtain ⟨f,hf,hm⟩ := Finset.mem_biUnion.mp hg
        exact (integral f hf).1 hm
    have pack := Finset.card_le_card both
    rw [Finset.card_union_of_disjoint sep,gcount,dcount] at pack
    have ncount : new.card ≤ D.card := by simpa [new] using (Finset.card_image_le (s:=D.attach) (f:=chosen))
    have card : S.card ≤ D.card+openGroups.card := (Finset.card_union_le ..).trans (by omega)
    exact (Nat.mul_le_mul_right Δ card).trans (by rwa [Nat.add_mul])
  · intro j hj
    by_cases rem : Disjoint (neighborhood j) G
    · obtain ⟨i,hi,le,ovr⟩ := cover j (Finset.mem_filter.mpr ⟨hj,rem⟩)
      let ii : D := ⟨i,hi⟩
      obtain ⟨h,hI,hJ⟩ := Finset.not_disjoint_iff.mp ovr
      have mem : chosen ii ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach ..))
      refine ⟨chosen ii,mem,?_⟩
      have fir := dist_triangle (client j) (loc h) (chosen ii)
      have sec := dist_triangle (loc h) (client i) (chosen ii)
      have n1 := near j hj h hJ
      have n2 := near i (csub hi) h hI
      have n3 := near i (csub hi) _ (pm ii)
      change dist (client i) (chosen ii) ≤ _ at n3
      rw [dist_comm (loc h) (client i)] at sec
      linarith
    · obtain ⟨h,hh,hG⟩ := Finset.not_disjoint_iff.mp rem
      obtain ⟨f,hf,hg⟩ := Finset.mem_biUnion.mp hG
      have eq := (integral f hf).2.2 h hg
      have nj := near j hj h hh
      rw [eq] at nj
      exact ⟨f,Finset.mem_union_left _ hf,by linarith [dist_nonneg (x := client j) (y := f)]⟩

/-- The terminal potential estimate in both cases of (12). In the
partially erased case the first-removal backup bounds the retained cap. -/
theorem terminal_residual (y V a b R' cost : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) (hV : 0 ≤ V)
    (ha : 0 ≤ a) (full : y=1 → cost ≤ 25*R'^2)
    (partialCase : y<1 → cost ≤ b ∧ b ≤ 25*R'^2) :
    cost-(a*V+(1-y)*b) ≤ 25*R'^2*y := by
  rcases hy'.eq_or_lt with eq | lt
  · rw [eq]; linarith only [full eq,mul_nonneg ha hV]
  · obtain ⟨cb,br⟩ := partialCase lt
    nlinarith only [cb,mul_nonneg ha hV,mul_le_mul_of_nonneg_right br hy]

/-- If an outside source erases an original identity at its first removal,
the Δ still-alive originals cannot all have unit incoming probability.
This forces a radius bound from (10b) and yields the 5R backup. -/
theorem first_removal_backup {X : Type*} [PseudoMetricSpace X]
    (F S : Finset I) (Δ : ℕ) (loc : I → X) (j : X) (i h : I)
    (R N τ : ℝ) (q : I → ℝ) (sub : S ⊆ F) (size : S.card=Δ)
    (target : i ∈ S) (source : h ∈ F) (positive : 0 < q h)
    (rad : ∀ s ∈ S, dist j (loc s) ≤ R)
    (range : ∀ f ∈ F, 0 ≤ q f ∧ q f ≤ 1) (total : ∑ f ∈ F, q f=Δ)
    (Npos : 0 ≤ N) (tpos : 0 ≤ τ) (tmax : τ ≤ 1/2)
    (rule : ∀ f ∈ F, (q f<1 → N*(1-τ*q f) ≤ dist (loc i) (loc f)) ∧
                         (0<q f → dist (loc i) (loc f) ≤ N*(1-τ*q f))) :
    dist j (loc h) ≤ 5*R := by
  have rpos := (dist_nonneg (x:=j) (y:=loc i)).trans (rad i target)
  by_cases inside : h ∈ S
  · linarith only [rad h inside,rpos]
  have deficit : ∃ t ∈ S, q t<1 := by
    by_contra! no
    have mass : (∑ t ∈ S, q t)=(Δ:ℝ) := by
      rw [Finset.sum_congr rfl (fun t ht => le_antisymm (range t (sub ht)).2 (no t ht))]
      simp [size]
    have lower := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset source sub)
      (fun t ht _ => (range t ht).1)
    rw [Finset.sum_insert inside,mass,total] at lower
    linarith
  obtain ⟨t,tS,small⟩ := deficit
  have pair := dist_triangle (loc i) j (loc t)
  rw [dist_comm (loc i) j] at pair
  have tbound : τ*q t ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left (range t (sub tS)).2 tpos
    linarith
  have lim := (rule t (sub tS)).1 small
  have cap : N ≤ 4*R := by
    nlinarith only [lim,mul_le_mul_of_nonneg_left tbound Npos,pair,rad i target,rad t tS]
  have reach := (rule h source).2 positive
  have tr := dist_triangle j (loc i) (loc h)
  nlinarith only [cap,reach,tr,rad i target,mul_nonneg Npos (mul_nonneg tpos positive.le)]

/-- The initial squared radius can be charged to the selected Δ original
copies. This is the first inequality after (8), allowing arbitrary ties. -/
theorem initial_radius {X : Type*} [PseudoMetricSpace X] (S : Finset I) (nonempty : S.Nonempty)
    (loc : I → X) (j : X) (Δ : ℕ) (size : S.card=Δ) :
    let R := S.sup' nonempty (fun i => dist j (loc i))
    let V := ∑ i ∈ S, (1/(Δ:ℝ))*dist j (loc i)^2
    R^2 ≤ Δ*V := by
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup' nonempty (fun i => dist j (loc i))
  have pos : 0 < Δ := size ▸ Finset.card_pos.mpr nonempty
  have pos' : (0:ℝ) < Δ := by exact_mod_cast pos
  simp only [eq,← Finset.mul_sum]
  have bound := Finset.single_le_sum (s:=S) (fun t _ => sq_nonneg (dist j (loc t))) hi
  rwa [← mul_assoc,mul_one_div_cancel pos'.ne',one_mul]

#print axioms first_removal_backup
#print axioms initial_radius

#print axioms complete_surviving
#print axioms terminal_residual
end
end KMeansCompletion
