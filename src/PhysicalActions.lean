import Copies
/-! The concrete pre-round action families. A heavy source uses one
singleton chunk per target. This retains the exact incidence graph and
meets the manuscript's chunk-size bound. -/
namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding
open scoped BigOperators Classical
noncomputable section

abbrev Action (F : Type*) (Δ : ℕ) := Copy F Δ × Option (Copy F Δ)

universe u
variable {F : Type u} {Δ : ℕ}

def outgoing (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (h : Copy F Δ) :=
  A.filter (fun i => (i,h) ∈ G)

def balanced (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) :=
  A.filter (fun h => (outgoing A G h).card=Δ)

def heavy (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (B : ℚ) :=
  A.filter (fun h => B*(Δ:ℚ) < (outgoing A G h).card)

def actionFor (H : Finset (Copy F Δ)) (h i : Copy F Δ) : Action F Δ :=
  (h,if h ∈ H then some i else none)

def unbalanced (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (B : ℚ) :=
  (A \ balanced A G).biUnion (fun h =>
    if h ∈ heavy A G B then (outgoing A G h).image (fun i => (h,some i))
    else {(h,none)})

def chunk (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (e : Action F Δ) :=
  match e.2 with
  | none => outgoing A G e.1
  | some i => (outgoing A G e.1) ∩ {i}

def fires (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (B : ℚ) (i : Copy F Δ) :=
  ((inbound A G i) \ balanced A G).image (fun h => actionFor (heavy A G B) h i)

def balanceSelect (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (raw : Finset (Copy F Δ)) :=
  (balanced A G).filter (fun h => clean (conflicts (balanced A G) (outgoing A G)) h raw)

def eraseBalanced (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (raw : Finset (Copy F Δ)) := (balanceSelect A G raw).biUnion (outgoing A G)

def eraseUnbalanced (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (B : ℚ)
    (raw : Finset (Action F Δ)) := (raw ∩ unbalanced A G B).biUnion (chunk A G)

def resetBalanced (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (B : ℚ)
    (raw : Finset (Copy F Δ)) := (heavy A G B ∪ balanceSelect A G raw).image Prod.fst

def resetUnbalanced (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (B : ℚ)
    (raw : Finset (Action F Δ)) :=
  (heavy A G B).image Prod.fst ∪ (raw ∩ unbalanced A G B).image (fun e => e.1.1)

theorem in_inbound (A : Finset J) (G : Finset (I × J)) (i h) :
    h ∈ inbound A G i ↔ h ∈ A ∧ (i,h) ∈ G := by simp [inbound]
theorem in_incoming (A : Finset J) (out : J → Finset I) (i h) :
    h ∈ incoming A out i ↔ h ∈ A ∧ i ∈ out h := by simp [incoming]

theorem fires_subset (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (B : ℚ) (i : Copy F Δ) (hi : i ∈ A) : fires A G B i ⊆ unbalanced A G B := by
  intro e he
  obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hin,nb⟩ := Finset.mem_sdiff.mp hh
  obtain ⟨ha,edge⟩ := (in_inbound ..).mp hin
  apply Finset.mem_biUnion.mpr
  refine ⟨h,Finset.mem_sdiff.mpr ⟨ha,nb⟩,?_⟩
  by_cases hv : h ∈ heavy A G B
  · simp only [hv,if_true,actionFor]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,edge⟩)
  · simp [hv,actionFor]

theorem partition_degree (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (B : ℚ) (i : Copy F Δ) (hi : i ∈ A) :
    (incoming (balanced A G) (outgoing A G) i).card + (fires A G B i).card = (inbound A G i).card := by
  have eq : incoming (balanced A G) (outgoing A G) i=inbound A G i ∩ balanced A G := by
    ext h
    simp [incoming,outgoing,inbound,balanced,hi,and_left_comm,and_comm]
    first | tauto | (intro h1 _; exact (Finset.mem_filter.mp h1).1)
  have inject : Function.Injective (fun h => actionFor (heavy A G B) h i) :=
    fun _ _ h => congrArg Prod.fst h
  rw [eq,fires,Finset.card_image_of_injective _ inject,add_comm]
  exact Finset.card_sdiff_add_card_inter ..

theorem balanced_cause (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (B : ℚ)
    (raw : Finset (Copy F Δ)) (i : Copy F Δ) (ei : i ∈ eraseBalanced A G raw) :
    ∃ h ∈ inbound A G i, h.1 ∈ resetBalanced A G B raw := by
  obtain ⟨h,hs,hh⟩ := Finset.mem_biUnion.mp ei
  have hb : h ∈ balanced A G := (Finset.mem_filter.mp hs).1
  exact ⟨h,(in_inbound ..).mpr ⟨(Finset.mem_filter.mp hb).1,(Finset.mem_filter.mp hh).2⟩,
    Finset.mem_image_of_mem _ (Finset.mem_union_right _ hs)⟩

private theorem chunk_subset (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (e : Action F Δ) : chunk A G e ⊆ outgoing A G e.1 := by
  unfold chunk
  split
  · exact Finset.Subset.rfl
  · exact Finset.inter_subset_left

theorem unbalanced_cause (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (B : ℚ)
    (raw : Finset (Action F Δ)) (i : Copy F Δ) (ei : i ∈ eraseUnbalanced A G B raw) :
    ∃ h ∈ inbound A G i, h.1 ∈ resetUnbalanced A G B raw := by
  obtain ⟨e,he,hc⟩ := Finset.mem_biUnion.mp ei
  obtain ⟨h,hin,hm⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp he).2
  have first : e.1=h := by
    split_ifs at hm
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
      rfl
    · obtain rfl := Finset.mem_singleton.mp hm
      rfl
  have ha := (Finset.mem_sdiff.mp hin).1
  refine ⟨e.1,(in_inbound ..).mpr ⟨first ▸ ha,(Finset.mem_filter.mp (chunk_subset A G e hc)).2⟩,?_⟩
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)

theorem fired_erases (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ)) (B : ℚ)
    (raw : Finset (Action F Δ)) (i : Copy F Δ) (hi : i ∈ A) :
    (∃ e ∈ fires A G B i, e ∈ raw) → i ∈ eraseUnbalanced A G B raw := by
  rintro ⟨e,hf,hr⟩
  refine Finset.mem_biUnion.mpr ⟨e,Finset.mem_inter.mpr ⟨hr,fires_subset A G B i hi hf⟩,?_⟩
  obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hf
  have hEdge := ((in_inbound ..).mp (Finset.mem_sdiff.mp hh).1).2
  by_cases hv : h ∈ heavy A G B
  · simp [chunk,actionFor,hv,outgoing,hi,hEdge]
  · simp [chunk,actionFor,hv,outgoing,hi,hEdge]

theorem clean_erases (A : Finset (Copy F Δ)) (G : Finset (Copy F Δ × Copy F Δ))
    (raw : Finset (Copy F Δ)) (i : Copy F Δ) :
    (∃ h ∈ incoming (balanced A G) (outgoing A G) i,
      clean (conflicts (balanced A G) (outgoing A G)) h raw) → i ∈ eraseBalanced A G raw := by
  rintro ⟨h,hh,ok⟩
  obtain ⟨hb,hit⟩ := (in_incoming ..).mp hh
  exact Finset.mem_biUnion.mpr ⟨h,Finset.mem_filter.mpr ⟨hb,ok⟩,hit⟩

#print axioms graph_on_copies
#print axioms partition_degree
#print axioms integral_persists
end
end KMeansPhysicalCopies
