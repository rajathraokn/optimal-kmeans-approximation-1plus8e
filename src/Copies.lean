import GraphMoments
import BatchSurvival

/-! Copy slots, the physical graph on them, and the actual erasure/reset
map of a round. A reset reuses the site's slots; old lineage is tracked
separately, so no reset slot can be counted as an original survivor. -/
namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding KMeansTargetLaw
open scoped BigOperators Classical
noncomputable section

abbrev Copy (F : Type*) (Δ : ℕ) := F × Fin Δ

def slots (Δ : ℕ) (site : F) : Finset (Copy F Δ) := {site} ×ˢ Finset.univ

@[simp] theorem mem_slots {Δ : ℕ} (i : Copy F Δ) (s : F) :
    i ∈ slots Δ s ↔ i.1 = s := by cases i; simp [slots, eq_comm]

@[simp] theorem card_slots (s : F) (Δ : ℕ) : (slots Δ s).card=Δ := by simp [slots]

def own (active : Finset (Copy F Δ)) (i : Copy F Δ) := active ∩ slots Δ i.1

def inbound (A : Finset J) (G : Finset (I × J)) (i : I) := A.filter (fun j => (i,j) ∈ G)

private theorem atom_slices (xs : List I) (J₀ : Finset J) (L : I → Law (Finset J))
    (distinct : xs.Nodup) (valid : ∀ i ∈ xs, ∀ a ∈ L i, a.2 ⊆ J₀)
    (G : Finset (I × J)) (reached : reachable (xs.map (edgeBlock J₀ L)) G) :
    G ⊆ xs.toFinset ×ˢ J₀ ∧ ∀ i ∈ xs, ∃ a ∈ L i, inbound J₀ G i = a.2 := by
  induction xs generalizing G with
  | nil =>
    have eq : G=∅ := reached
    simp [eq]
  | cons i xs ih =>
    obtain ⟨entry,hm,tail,good,rfl⟩ := reached
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    have av := valid i (by simp) a ha
    obtain ⟨tail_sub,tails⟩ := ih (List.nodup_cons.mp distinct).2
      (fun j hj => valid j (List.mem_cons_of_mem _ hj)) tail good
    have inside (h : J) : (i,h) ∉ tail := by
      intro hin
      exact (List.nodup_cons.mp distinct).1 (List.mem_toFinset.mp (Finset.mem_product.mp (tail_sub hin)).1)
    constructor
    · intro v hv
      simp only [Finset.mem_union] at hv
      rcases hv with u | t
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp u
        exact Finset.mem_product.mpr ⟨by simp, av hj⟩
      · obtain ⟨m,n⟩ := Finset.mem_product.mp (tail_sub t)
        exact Finset.mem_product.mpr ⟨by simp [m],n⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | inTail
      · refine ⟨a,ha,?_⟩
        ext h
        simp [inbound,tag,inside]
        exact fun h => av h
      · obtain ⟨b,hb,eq⟩ := tails j inTail
        refine ⟨b,hb,?_⟩
        have ne : i ≠ j := by rintro rfl; exact (List.nodup_cons.mp distinct).1 inTail
        rw [← eq]
        ext h
        simp [inbound,tag,ne]

/-- Reset all slots at opened sites, after erasing all selected targets. -/
def nextActive (active erased : Finset (Copy F Δ)) (reset : Finset F) :=
  (active \ erased) ∪ reset.biUnion (slots Δ)

/-- Old copies physically present after this round. The reset additionally
kills all original identities at its site even when their slots refill. -/
def oldSurvivors (orig erased : Finset (Copy F Δ)) (reset : Finset F) :=
  (orig \ erased).filter (fun i => i.1 ∉ reset)

@[simp] theorem mem_next (active erased : Finset (Copy F Δ)) (reset : Finset F) (i : Copy F Δ) :
    i ∈ nextActive active erased reset ↔ (i ∈ active ∧ i ∉ erased) ∨ i.1 ∈ reset := by
  simp [nextActive]

@[simp] theorem mem_old (orig erased : Finset (Copy F Δ)) (reset : Finset F) (i : Copy F Δ) :
    i ∈ oldSurvivors orig erased reset ↔ (i ∈ orig ∧ i ∉ erased) ∧ i.1 ∉ reset := by
  simp [oldSurvivors]

theorem old_in_next (active orig erased : Finset (Copy F Δ)) (reset : Finset F)
    (sub : orig ⊆ active) : oldSurvivors orig erased reset ⊆ nextActive active erased reset := by
  intro i hi
  obtain ⟨⟨old,kept⟩,_⟩ := (mem_old ..).mp hi
  exact (mem_next ..).mpr (Or.inl ⟨sub old,kept⟩)

theorem mass_persists (active erased : Finset (Copy F Δ)) (reset : Finset F)
    (mass : Δ ≤ active.card) (guarded : erased.Nonempty → reset.Nonempty) :
    Δ ≤ (nextActive active erased reset).card := by
  rcases reset.eq_empty_or_nonempty with h | ⟨s,hs⟩
  · have ez : erased=∅ := Finset.not_nonempty_iff_eq_empty.mp (by simpa [h] using guarded)
    simpa [nextActive,h,ez] using mass
  · refine (card_slots s Δ).symm.le.trans (Finset.card_le_card ?_)
    intro i hi
    exact (mem_next ..).mpr (.inr ((mem_slots _ _).mp hi ▸ hs))

/-- If an integral site loses a slot, its own group is reset. This
property follows from each incoming set's exact degree and own inclusion. -/
theorem integral_persists (active erased : Finset (Copy F Δ)) (reset : Finset F)
    (G : Finset (Copy F Δ × Copy F Δ)) (s : F) (full : slots Δ s ⊆ active)
    (degree : ∀ i ∈ active, (inbound active G i).card=Δ ∧ own active i ⊆ inbound active G i)
    (cause : ∀ i ∈ erased, ∃ h ∈ inbound active G i, h.1 ∈ reset) :
    slots Δ s ⊆ nextActive active erased reset := by
  intro i hi
  have site := (mem_slots _ _).mp hi
  by_cases gone : i ∈ erased
  · obtain ⟨h,hh,openH⟩ := cause i gone
    have eq : own active i = slots Δ s := by
      change active ∩ slots Δ i.1 = _
      rw [site]; exact Finset.inter_eq_right.mpr full
    have D := degree i (full hi)
    have allSites : slots Δ s = inbound active G i := Finset.eq_of_subset_of_card_le (eq ▸ D.2) (by rw [D.1,card_slots])
    have hs := (mem_slots _ _).mp (allSites.symm ▸ hh)
    exact (mem_next ..).mpr (.inr (by rwa [site,← hs]))
  · exact (mem_next ..).mpr (.inl ⟨full hi,gone⟩)

end
end KMeansPhysicalCopies
