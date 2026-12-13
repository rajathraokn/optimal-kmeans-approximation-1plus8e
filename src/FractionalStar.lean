import SignedRounding

namespace KMeansSignedGrid
open KMeansLinkedGrid KMeansStageA KMeansBundleClosing KMeansChordObjective
variable [LinearOrder ι]
open scoped BigOperators

def normalizedPlan (E : Finset ι) (u q : Point ι) (b : Quadratic ι) (ts : List (Term ι)) :=
  let box := width (weight u) q
  rounded (aggregate box b ts) (plusSet E u) (freeSet E u) (minusSet E u) box (start (weight u) q)

omit [LinearOrder ι] in
theorem weight_pos (u : Point ι) (i : ι) : 0<weight u i := by
  dsimp [weight]; split <;> rename_i h <;> linarith

/-- Classify the actual linked rounding output for use by the cyclic
settlement, with the same fractional part in raw and normalized coordinates. -/
theorem classify_plan (E : Finset ι) (u q : Point ι) (b : Quadratic ι) (ts : List (Term ι))
    (nn : ∀ i ∈ E,0≤q i) (bok : ∀ S ∈ [plusSet E u,freeSet E u,minusSet E u],b.admissible S)
    (terms : ∀ t ∈ ts, 0≤t.weight ∧ t.indices.Nodup ∧ ∀ i ∈ t.indices,∀ j ∈ t.indices,0≤t.coeff i*t.coeff j) :
    let box := width (weight u) q
    let y := normalizedPlan E u q b ts
    let X := planned E u q b ts
    (aggregate box b ts).eval y ≤ (aggregate box b ts).eval (start (weight u) q) ∧
    ((∀ i ∈ E,y i=0 ∨ y i=box i) ∨ ∃ e ∈ minusSet E u,∃ ξ : ℚ,
      0<ξ ∧ ξ<1 ∧ y e=box e*ξ ∧ X e=(⌊q e⌋₊:ℚ)+ξ ∧
      ∀ i ∈ E,i≠e → y i=0 ∨ y i=box i) := by
  let A := plusSet E u
  let B := freeSet E u
  let N := minusSet E u
  let β := weight u
  let box := width β q
  let y := normalizedPlan E u q b ts
  obtain ⟨ab,an,bn,all⟩ := partition E u
  have unit (i : ι) (hi : i ∈ A∪B) : β i=1 := by
    rcases Finset.mem_union.mp hi with p|z
    · exact if_neg (not_lt.mpr (show 0<u i from (Finset.mem_filter.mp p).2).le)
    · exact if_neg (not_lt.mpr (Finset.mem_filter.mp z).2.ge)
  obtain ⟨ends,_,_,one,fit,down⟩ := normalized_weighted b ts A B N β q ab an bn
    (fun i _ => weight_pos u i) unit (fun i hi => nn i (all ▸ hi)) bok terms
  change (movable N box y).card≤1 at one
  change fits N box y at fit
  have off (i : ι) (hi : i ∈ E) (out : i ∉ movable N box y) : y i=0 ∨ y i=box i := by
    by_cases closed : i ∈ A∪B
    · exact ends i closed
    · have hN : i ∈ N := (Finset.mem_union.mp (all.symm ▸ hi)).resolve_left closed
      obtain ⟨lo,up⟩ := fit i hN
      by_contra! h
      exact out (Finset.mem_filter.mpr ⟨hN,lt_of_le_of_ne lo h.1.symm,lt_of_le_of_ne up h.2⟩)
  refine ⟨down,?_⟩
  by_cases some : (movable N box y).Nonempty
  · obtain ⟨e,he⟩ := some
    obtain ⟨inN,lo,hi⟩ := Finset.mem_filter.mp he
    have ep : 0<box e := lo.trans hi
    have eqw : box e=β e := by
      change β e*intervalWidth q e=β e
      unfold intervalWidth
      split
      · rename_i h
        have zero : box e=0 := by change β e*(if q e=↑⌊q e⌋₊ then 0 else 1)=0; rw [if_pos h,mul_zero]
        linarith
      · ring
    let ξ := y e/β e
    have pos := weight_pos u e
    refine Or.inr ⟨e,inN,ξ,div_pos lo pos,(div_lt_one pos).mpr (hi.trans_eq eqw),?_,rfl,?_⟩
    · change y e=box e*ξ
      rw [eqw]
      dsimp [ξ]
      field_simp [show β e ≠ 0 from pos.ne']
    · intro i hi different
      exact off i hi (fun mem => different (Finset.card_le_one.mp one i mem e he))
  · exact Or.inl (fun i hi => off i hi (fun h => some ⟨i,h⟩))

#print axioms classify_plan
end KMeansSignedGrid
