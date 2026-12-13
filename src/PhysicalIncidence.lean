import PhysicalShadow

/-! A per-client incidence bound independent of the number of sites or
the heavy threshold. Each relevant action in a no-forced-touch round
has a witness among the Δ incoming edges of an old client copy. -/
namespace KMeansPhysicalCopies
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

def possible (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) : Finset (Action F Δ) :=
  (balanced A G).image (fun h => (h,none)) ∪ unbalanced A G B

def incident (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (i : Copy F Δ) :=
  (inbound A G i).image (fun h =>
    if h ∈ balanced A G then (h,none) else actionFor (heavy A G B) h i)

theorem chosen_possible (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ) :
    chosen A G B w ⊆ possible A G B := by
  cases w with
  | inl raw =>
    intro e he
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hh).1)
  | inr raw => exact Finset.inter_subset_right.trans Finset.subset_union_right

private theorem represents (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (e : Action F Δ)
    (can : e ∈ possible A G B) :
    e.1 ∈ A ∧ (if e.1 ∈ balanced A G then e.2=none
      else if e.1 ∈ heavy A G B then ∃ i ∈ outgoing A G e.1, e.2=some i else e.2=none) := by
  rcases Finset.mem_union.mp can with ordinary | other
  · obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp ordinary
    exact ⟨(Finset.mem_filter.mp hh).1,by simp only [hh,if_pos]⟩
  · obtain ⟨h,hh,mem⟩ := Finset.mem_biUnion.mp other
    obtain ⟨active,nb⟩ := Finset.mem_sdiff.mp hh
    split_ifs at mem with hv
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
      exact ⟨active,by simpa only [nb,hv,if_false,if_true,Option.some.injEq,exists_prop,exists_eq_right'] using hi⟩
    · obtain rfl := Finset.mem_singleton.mp mem
      exact ⟨active,by simp [nb,hv]⟩

private theorem hitting_incident (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (e : Action F Δ)
    (can : e ∈ possible A G B) (i : Copy F Δ) (hit : i ∈ chunk A G e) : e ∈ incident A G B i := by
  obtain ⟨active,form⟩ := represents A G B e can
  have out : i ∈ outgoing A G e.1 := by
    unfold chunk at hit
    split at hit
    · exact hit
    · exact (Finset.mem_inter.mp hit).1
  apply Finset.mem_image.mpr
  refine ⟨e.1,(in_inbound ..).mpr ⟨active,(Finset.mem_filter.mp out).2⟩,?_⟩
  apply Prod.ext
  · split_ifs <;> rfl
  · by_cases bal : e.1 ∈ balanced A G
    · simpa only [bal,if_true] using (show e.2=none by simpa only [bal,if_true] using form).symm
    · by_cases hv : e.1 ∈ heavy A G B
      · obtain ⟨j,_,hj⟩ := (show ∃ j ∈ outgoing A G e.1, e.2=some j by simpa only [bal,hv,if_false,if_true] using form)
        have eq : i=j := Finset.mem_singleton.mp (Finset.mem_inter.mp (show i ∈ outgoing A G e.1 ∩ {j} by
          simpa only [chunk,hj] using hit)).2
        simp [bal,actionFor,hv,hj,eq]
      · simpa only [bal,hv,if_false,actionFor] using
          (show e.2=none by simpa only [bal,hv,if_false] using form).symm

/-- An internal action whose source has no forced site erases its own
slot through its own edge. -/
private theorem internal_hits (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (e : Action F Δ)
    (can : e ∈ possible A G B) (inside : e.1 ∈ S)
    (ownEdge : ∀ i ∈ A, own A i ⊆ inbound A G i)
    (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G B) : e.1 ∈ chunk A G e := by
  obtain ⟨active,form⟩ := represents A G B e can
  have nh : e.1 ∉ heavy A G B := fun heavyH => clear e.1 inside (Finset.mem_image_of_mem _ heavyH)
  have no : e.2=none := by
    by_cases b : e.1 ∈ balanced A G <;> simpa only [b,nh,if_true,if_false] using form
  have self : e.1 ∈ own A e.1 := Finset.mem_inter.mpr ⟨active,(mem_slots ..).mpr rfl⟩
  have edge := ((in_inbound ..).mp (ownEdge e.1 active self)).2
  simpa only [chunk,no] using (show e.1 ∈ outgoing A G e.1 from Finset.mem_filter.mpr ⟨active,edge⟩)

theorem relevant_count (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (live : S ⊆ A)
    (degree : ∀ i ∈ A, (inbound A G i).card=Δ ∧ own A i ⊆ inbound A G i)
    (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G B) :
    (relevantSet S A G (possible A G B)).card ≤ S.card*Δ := by
  have cover : relevantSet S A G (possible A G B) ⊆ S.biUnion (incident A G B) := by
    intro e he
    obtain ⟨can,mem⟩ := Finset.mem_filter.mp he
    rcases mem with inside | ⟨i,hi⟩
    · have h := internal_hits A S G B e can inside (fun i hi => (degree i hi).2) clear
      exact Finset.mem_biUnion.mpr ⟨e.1,inside,hitting_incident A G B e can e.1 h⟩
    · obtain ⟨inS,inChunk⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_biUnion.mpr ⟨i,inS,hitting_incident A G B e can i inChunk⟩
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ ∑ i ∈ S, (incident A G B i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, Δ := Finset.sum_le_sum fun i hi =>
      (Finset.card_image_le : (incident A G B i).card ≤ (inbound A G i).card).trans (degree i (live hi)).1.le
    _ = _ := by simp

#print axioms relevant_count
end
end KMeansPhysicalCopies
