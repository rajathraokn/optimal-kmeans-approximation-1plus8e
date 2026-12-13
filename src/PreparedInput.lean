import PreparedAccuracy

namespace KMeansHistory
open KMeansPhysicalCopies
open scoped Classical
noncomputable section

/-- Only restricted grid construction is supplied by the caller. The outer
search and the analysis use the metric and finite sets of the actual input. -/
def MetricInput.GridBuilder (I : MetricInput) (E : FixedAccuracy ε) (L : Finset (Fin I.n) → Type*) :=
  letI : MetricSpace (Fin I.n) := I.space
  ∀ G, HardRestriction I.clients I.facilities I.k G →
    RestrictedGrid (L G) (Fin I.n) I.d I.clients G I.k (2^E.exponent) E.error

def MetricInput.preparedMask (I : MetricInput) (E : FixedAccuracy ε) (L : Finset (Fin I.n) → Type*)
    [∀ G, LinearOrder (L G)] (builder : I.GridBuilder E L) : List Bool :=
  letI : MetricSpace (Fin I.n) := I.space
  let choose := gridChoice I.d (fun _ _ => rfl) I.clients I.facilities I.k L E.schedule E.error builder
  mask (qExact I.d I.clients I.facilities (fun G => restrictedSelection I.clients G I.k choose)
    I.k E.depth (E.schedule.allowance E.error))

theorem MetricInput.prepared_output (I : MetricInput) (E : FixedAccuracy ε) (he : 0<ε)
    (L : Finset (Fin I.n) → Type*) [∀ G, LinearOrder (L G)] [∀ G,Fintype (L G)]
    (builder : I.GridBuilder E L) (boxes : KMeansKernel.remaining) :
    let out := I.preparedMask E L builder
    let S := readMask I.n out
    out.length=I.n ∧ S ⊆ I.facilities ∧ S.card=I.k ∧
      ∀ O ⊆ I.facilities,O.card=I.k → (rationalCost I.d I.clients S:ℝ)≤
        (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ) := by
  letI : MetricSpace (Fin I.n) := I.space
  have cmp := E.bound he I.d (fun _ _ => rfl) I.clients I.facilities I.k L builder boxes
  dsimp only at cmp
  dsimp only [MetricInput.preparedMask]
  rw [readMask_mask]
  obtain ⟨O,sub,card⟩ := Finset.exists_subset_card_eq I.capacity
  have pos (O : Finset (Fin I.n)) (c : O.card=I.k) := Finset.card_pos.mp (c ▸ I.positive)
  have f := cmp O sub (pos O card) card
  exact ⟨List.length_ofFn,f.1,f.2.1,fun Q hQ cq => (cmp Q hQ (pos Q cq) cq).2.2.2⟩

#print axioms MetricInput.prepared_output
end
end KMeansHistory
