import TerminalCenters
import CountHistories
import PhysicalTracked
import RestrictedRun

namespace KMeansPhysicalCopies
open KMeansHistory KMeansCountLaw

def copySlots [DecidableEq F] (Δ : ℕ) (f : F) : Finset (Copy F Δ) := {f} ×ˢ Finset.univ

def integralSites [DecidableEq F] (A : Finset (Copy F Δ)) : Finset F :=
  (A.image Prod.fst).filter fun f => copySlots Δ f ⊆ A

theorem copySlots_eq [DecidableEq F] (Δ : ℕ) (f : F) : copySlots Δ f=slots Δ f := by
  ext x
  cases x
  simp [copySlots,slots]

theorem integralSites_eq [DecidableEq F] (A : Finset (Copy F Δ)) :
    integralSites A=fullSites A := by
  ext f
  simp [integralSites,fullSites,copySlots_eq]

def intact [DecidableEq F] (C : Finset J) (original remaining : J → Finset (Copy F Δ)) :=
  C.filter fun j => remaining j = original j

/-- All choices here depend only on physical copy labels and rational input radii. -/
def physicalCenters [LinearOrder F] [LinearOrder J] (C : Finset J) (original : J → Finset (Copy F Δ))
    (R : J → ℚ) (fallback : F) (s : State F J Δ) : Finset F :=
  centers (intact C original s.old) original R Prod.fst (copySlots Δ) (integralSites s.active) fallback

theorem physicalCenters_spec [LinearOrder F] [LinearOrder J] [PseudoMetricSpace X]
    (C : Finset J) (original : J → Finset (Copy F Δ)) (R : J → ℚ)
    (fallback : F) (s : State F J Δ) (positive : 0<Δ) (size : ∀ j ∈ C, (original j).card=Δ)
    (site : F → X) (client : J → X)
    (near : ∀ j ∈ C, ∀ t ∈ original j, dist (client j) (site t.1) ≤ (R j:ℝ)) :
    let S := physicalCenters C original R fallback s
    S.Nonempty ∧ fullSites s.active ⊆ S ∧ S ⊆ insert fallback (s.active.image Prod.fst) ∧
      S.card*Δ ≤ s.active.card ∧
      ∀ j ∈ C, s.old j = original j → ∃ f ∈ S, dist (client j) (site f) ≤ 3*(R j:ℝ) := by
  let I := intact C original s.old
  let full := integralSites s.active
  have fullSub : full ⊆ s.active.image Prod.fst := Finset.filter_subset _ _
  have mem j (h : j ∈ I) : j ∈ C ∧ s.old j = original j := Finset.mem_filter.mp h
  have live j (hj : j ∈ I) : original j ⊆ s.active ∧ (original j).card=Δ :=
    ⟨(mem j hj).2 ▸ s.lineage j,size j (mem j hj).1⟩
  have opened (f) (hf : f ∈ full) :
      copySlots Δ f ⊆ s.active ∧ (copySlots Δ f).card=Δ ∧ ∀ t ∈ copySlots Δ f, t.1=f := by
    refine ⟨(Finset.mem_filter.mp hf).2,by rw [copySlots_eq,card_slots],?_⟩
    intro t ht
    exact (mem_slots ..).mp (copySlots_eq Δ f ▸ ht)
  have separate : (↑full : Set F).PairwiseDisjoint (copySlots Δ) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro x h g
    exact ne (((opened _ ha).2.2 x h).symm.trans ((opened _ hb).2.2 x g))
  obtain ⟨ne,retained,sub,packed,covered⟩ := centers_spec I s.active original R Prod.fst
    (copySlots Δ) full fallback site client Δ positive s.mass live
    (fun j h => near j (mem j h).1) opened separate
  refine ⟨ne,integralSites_eq s.active ▸ retained,?_,packed,?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp (sub hf) with eq | both
    · exact Finset.mem_insert.mpr (.inl eq)
    · exact Finset.mem_insert_of_mem ((Finset.union_subset fullSub Finset.Subset.rfl) both)
  · intro j hj intactUnit
    exact covered j (Finset.mem_filter.mpr ⟨hj,intactUnit⟩)

#print axioms physicalCenters_spec
end KMeansPhysicalCopies
