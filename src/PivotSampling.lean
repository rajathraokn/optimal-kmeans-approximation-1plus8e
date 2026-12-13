import PivotGraph
import PivotTransition

namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding
universe u v
variable {F : Type u} {C : Type v} {Δ : ℕ}

structure State (F : Type u) (C : Type v) (Δ : ℕ) where
  active : Finset (Copy F Δ)
  old : C → Finset (Copy F Δ)
  mass : Δ ≤ active.card
  lineage : ∀ c, old c ⊆ active

structure Clock (Δ : ℕ) where
  τ : ℚ
  B : ℚ
  p : ℚ
  φ : ℚ
  ℓ : ℚ
  positive : 0 < Δ
  taper : 0 < τ ∧ τ ≤ 1/2
  nonnegative : 0 ≤ p
  boost : 0 ≤ φ ∧ φ ≤ 1
  legal : p*(1+φ) ≤ 1
  rate : p*(Δ:ℚ)=2*ℓ
  tick : 0 ≤ ℓ
  small : 4*(Δ:ℚ)^2*p ≤ 1/2

structure Geometry (F : Type u) where
  d : F → F → ℚ
  nonnegative : ∀ i j, 0 ≤ d i j
  diagonal : ∀ i, d i i=0

def admissible (A : Finset (Copy F Δ)) (G : Graph F Δ) :=
  ∀ i ∈ A, (inbound A G i).card=Δ ∧ own A i ⊆ inbound A G i

variable [DecidableEq F] [LinearOrder (Copy F Δ)]

private def siteCopies (A : Finset (Copy F Δ)) (i : Copy F Δ) := A.filter fun h => h.1 = i.1

omit [LinearOrder (Copy F Δ)] in
private theorem siteCopies_eq (A : Finset (Copy F Δ)) (i : Copy F Δ) : siteCopies A i = own A i := by
  ext h
  simp [siteCopies,own,mem_slots]

def clippedNode (A : Finset (Copy F Δ)) (geom : Geometry F) (τ : ℚ) (i : Copy F Δ) :=
  KMeansPivot.node A (siteCopies A i) (fun h => geom.d i.1 h.1) τ Δ

def pivotNode (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ) (i : Copy F Δ) :=
  clippedNode A geom clock.τ i

theorem pivotNode_spec (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ)
    (mass : Δ ≤ A.card) (i : Copy F Δ) :
    let N := (pivotNode A geom clock i).1
    let q := (pivotNode A geom clock i).2
    0 ≤ N ∧ (∑ h ∈ A, q h)=Δ ∧ (∀ h ∈ own A i, q h=1) ∧
    ∀ h ∈ A, (0 ≤ q h ∧ q h ≤ 1) ∧
      (q h<1 → N*(1-clock.τ*q h) ≤ geom.d i.1 h.1) ∧
      (0<q h → geom.d i.1 h.1 ≤ N*(1-clock.τ*q h)) := by
  rw [← siteCopies_eq]
  apply KMeansPivot.node_spec _ _ _ _ _ (fun h _ => geom.nonnegative _ _) clock.taper.1 clock.taper.2 mass
  · intro h hh
    obtain ⟨av,site⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨av,by simp [site,geom.diagonal]⟩
  · have sub : siteCopies A i ⊆ slots Δ i.1 := fun h hh => (mem_slots h _).mpr (Finset.mem_filter.mp hh).2
    exact (Finset.card_le_card sub).trans_eq (card_slots ..)

variable [LinearOrder (Copy F Δ × Copy F Δ)]

def pivotGraph (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ) (mass : Δ ≤ A.card) :=
  KMeansPivot.graph A A Δ (fun i => (pivotNode A geom clock i).2)
    (fun i _ h hh => ((pivotNode_spec A geom clock mass i).2.2.2 h hh).1)
    (fun i _ => (pivotNode_spec A geom clock mass i).2.1)

theorem pivotGraph_spec (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ) (mass : Δ ≤ A.card) :
    let M := (pivotGraph A geom clock mass).val
    let q := fun i => (pivotNode A geom clock i).2
    IsLaw M ∧ M.length ≤ (1+A.card*A.card)^2+1 ∧
      (∀ a ∈ M, a.2 ⊆ A ×ˢ A ∧ admissible A a.2 ∧ ∀ i ∈ A, ∀ h ∈ inbound A a.2 i, 0 < q i h) ∧
      (∀ i ∈ A, ∀ h ∈ A, mean M (hit {(i,h)}) = q i h) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ h ∈ A, ∀ g ∈ A, mean M (hit {(i,h),(j,g)}) = q i h*q j g := by
  obtain ⟨ok,len,rows,one,pairs⟩ := KMeansPivot.graph_spec A A Δ (fun i => (pivotNode A geom clock i).2)
    (fun i _ h hh => ((pivotNode_spec A geom clock mass i).2.2.2 h hh).1)
    (fun i _ => (pivotNode_spec A geom clock mass i).2.1)
  refine ⟨ok,len,?_,one,?_⟩
  rotate_left
  · intro i hi j hj ne h hh g hg
    convert pairs i hi j hj ne h hh g hg using 3
    · rfl
    · ext x; simp
  intro a ha
  obtain ⟨sub,shape⟩ := rows a ha
  refine ⟨sub,?_,fun i hi => (shape i hi).2.2⟩
  intro i hi
  refine ⟨(shape i hi).1,?_⟩
  intro h hh
  have mem : h ∈ siteCopies A i := siteCopies_eq A i ▸ hh
  exact (shape i hi).2.1 h ((Finset.mem_filter.mp mem).1) ((pivotNode_spec A geom clock mass i).2.2.1 h hh)

end KMeansPhysicalCopies
