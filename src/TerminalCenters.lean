import TerminalGreedy

namespace KMeansPhysicalCopies
open KMeansCompletion

def bundleCenter [LinearOrder F] (fallback : F) (site : U → F) (N : Finset U) : F :=
  if h : (N.image site).Nonempty then (N.image site).min' h else fallback

theorem bundleCenter_mem [LinearOrder F] (fallback : F) (site : U → F) (N : Finset U)
    (ne : N.Nonempty) : ∃ t ∈ N, site t = bundleCenter fallback site N := by
  apply Finset.mem_image.mp
  simp only [bundleCenter, dif_pos (ne.image site)]
  exact Finset.min'_mem _ _

def packClients [LinearOrder J] [DecidableEq U] (C : Finset J) (N : J → Finset U)
    (R : J → ℚ) (occupied : Finset U) : Finset J :=
  let rest := C.filter fun j => Disjoint (N j) occupied
  scan N R rest.card rest

def baseCenters [LinearOrder J] [LinearOrder F] [DecidableEq U] (C : Finset J)
    (N : J → Finset U) (R : J → ℚ) (site : U → F) (group : F → Finset U)
    (full : Finset F) (fallback : F) : Finset F :=
  full ∪ (packClients C N R (full.biUnion group)).image (fun j => bundleCenter fallback site (N j))

def centers [LinearOrder J] [LinearOrder F] [DecidableEq U] (C : Finset J)
    (N : J → Finset U) (R : J → ℚ) (site : U → F) (group : F → Finset U)
    (full : Finset F) (fallback : F) : Finset F :=
  let S := baseCenters C N R site group full fallback
  if S.Nonempty then S else {fallback}

/-- One computed set simultaneously satisfies the packing and connection bounds.
The client and site maps may take values in the same ambient pseudometric space. -/
theorem centers_spec [LinearOrder J] [LinearOrder F] [DecidableEq U] [PseudoMetricSpace X]
    (C : Finset J) (A : Finset U) (N : J → Finset U) (R : J → ℚ)
    (site : U → F) (group : F → Finset U) (full : Finset F) (fallback : F)
    (loc : F → X) (client : J → X) (Δ : ℕ) (positive : 0<Δ) (mass : Δ≤A.card)
    (live : ∀ j ∈ C, N j ⊆ A ∧ (N j).card=Δ)
    (near : ∀ j ∈ C, ∀ t ∈ N j, dist (client j) (loc (site t)) ≤ (R j:ℝ))
    (openings : ∀ f ∈ full, group f ⊆ A ∧ (group f).card=Δ ∧ ∀ t ∈ group f, site t=f)
    (separate : (↑full : Set F).PairwiseDisjoint group) :
    let S := centers C N R site group full fallback
    S.Nonempty ∧ full ⊆ S ∧ S ⊆ insert fallback (full ∪ A.image site) ∧ S.card*Δ ≤ A.card ∧
      ∀ j ∈ C, ∃ f ∈ S, dist (client j) (loc f) ≤ 3*(R j:ℝ) := by
  let G := full.biUnion group
  let rest := C.filter fun j => Disjoint (N j) G
  let D := packClients C N R G
  let pick := fun j => bundleCenter fallback site (N j)
  let B := baseCenters C N R site group full fallback
  let S := centers C N R site group full fallback
  have ne j (hj : j ∈ C) : (N j).Nonempty := Finset.card_pos.mp ((live j hj).2 ▸ positive)
  have rg : rest ⊆ C := Finset.filter_subset _ _
  obtain ⟨sel,pairs,cover⟩ := scan_valid N R rest.card rest (le_refl _) (fun j hj => ne j (rg hj))
  change D ⊆ rest at sel
  change (↑D : Set J).PairwiseDisjoint N at pairs
  have chosen (j) (hj : j ∈ D) := bundleCenter_mem fallback site (N j) (ne j (rg (sel hj)))
  have intact : full ⊆ B := Finset.subset_union_left
  have allow : B ⊆ full ∪ A.image site := by
    apply Finset.union_subset Finset.subset_union_left
    intro f hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨t,ht,eq⟩ := chosen j hj
    exact Finset.mem_union_right _ (eq ▸ Finset.mem_image_of_mem site ((live j (rg (sel hj))).1 ht))
  have pack : B.card*Δ ≤ A.card := by
    let P := D.biUnion N
    have split : Disjoint P G := by
      apply Finset.disjoint_left.mpr
      intro t ht
      obtain ⟨j,hj,mem⟩ := Finset.mem_biUnion.mp ht
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp (sel hj)).2 mem
    have inside : P ∪ G ⊆ A := by
      apply Finset.union_subset
      · intro t h
        obtain ⟨j,hj,m⟩ := Finset.mem_biUnion.mp h
        exact (live j (rg (sel hj))).1 m
      · intro t h
        obtain ⟨f,hf,m⟩ := Finset.mem_biUnion.mp h
        exact (openings f hf).1 m
    have pc : P.card=D.card*Δ := by
      rw [Finset.card_biUnion pairs,Finset.sum_congr rfl (fun j hj => (live j (rg (sel hj))).2)]
      simp
    have gc : G.card=full.card*Δ := by
      rw [Finset.card_biUnion separate,Finset.sum_congr rfl (fun f hf => (openings f hf).2.1)]
      simp
    have bd := Finset.card_le_card inside
    rw [Finset.card_union_of_disjoint split,pc,gc,← Nat.add_mul] at bd
    have bs : B.card ≤ D.card+full.card := (Finset.card_union_le ..).trans
      (by change full.card+(D.image pick).card ≤ D.card+full.card
          rw [Nat.add_comm]; exact Nat.add_le_add_right Finset.card_image_le _)
    exact (Nat.mul_le_mul_right Δ bs).trans bd
  have serve (j) (hj : j ∈ C) : ∃ f ∈ B, dist (client j) (loc f) ≤ 3*(R j:ℝ) := by
    by_cases apart : Disjoint (N j) G
    · obtain ⟨i,hi,rad,ovr⟩ := cover j (Finset.mem_filter.mpr ⟨hj,apart⟩)
      change i ∈ D at hi
      obtain ⟨t,ti,tj⟩ := Finset.not_disjoint_iff.mp ovr
      obtain ⟨v,hv,eq⟩ := chosen i hi
      have chosenNear := near i (rg (sel hi)) v hv
      rw [eq] at chosenNear
      exact ⟨pick i,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),
        through_overlap _ _ _ _ _ _ (near j hj t tj) (near i (rg (sel hi)) t ti)
          chosenNear (by exact_mod_cast rad)⟩
    · obtain ⟨t,hn,hg⟩ := Finset.not_disjoint_iff.mp apart
      obtain ⟨f,hf,ht⟩ := Finset.mem_biUnion.mp hg
      have close := near j hj t hn
      rw [(openings f hf).2.2 t ht] at close
      exact ⟨f,intact hf,by linarith only [close,dist_nonneg (x:=client j) (y:=loc f)]⟩
  change S.Nonempty ∧ full ⊆ S ∧ S ⊆ insert fallback (full ∪ A.image site) ∧ S.card*Δ ≤ A.card ∧
    ∀ j ∈ C, ∃ f ∈ S, dist (client j) (loc f) ≤ 3*(R j:ℝ)
  by_cases nB : B.Nonempty
  · have eq : S=B := if_pos nB
    rw [eq]
    exact ⟨nB,intact,allow.trans (Finset.subset_insert ..),pack,serve⟩
  · have eq : S={fallback} := if_neg nB
    rw [eq]
    refine ⟨Finset.singleton_nonempty _,?_,?_,by simpa using mass,?_⟩
    · intro f hf; exact (nB ⟨f,intact hf⟩).elim
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
    · intro j hj
      obtain ⟨f,hf,_⟩ := serve j hj
      exact (nB ⟨f,hf⟩).elim

#print axioms centers_spec
end KMeansPhysicalCopies
