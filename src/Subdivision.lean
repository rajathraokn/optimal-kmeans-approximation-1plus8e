import Gap

namespace KMeansCentered
open KMeansBox KMeansKernel

abbrev Region := Fin 4 → Box

def tubeCheck (B : Region) : Bool :=
  let W := (1:Box)-B 2-B 3
  let w := (1-B 0)*B 1
  decide (0 < W.lo ∧ w.hi ≤ 31/1000 ∧
    969/1000*W.hi ≤ (B 2).lo ∧ (B 2).hi ≤ 1031/1000*W.lo ∧
    969/1000*W.hi ≤ (B 3).lo ∧ (B 3).hi ≤ 1031/1000*W.lo)

def Certified (B : Region) (e e' : Bool) : Prop :=
  ∀ (p : Fin 4 → ℝ), (∀ i, (B i).holds (p i)) → 0 ≤ p 2 → 0 ≤ p 3 → p 2+p 3 < 1 →
    ordered e e' (p 2) (p 3) →
    ¬localTube e e' (p 2/(1-p 2-p 3)) (p 3/(1-p 2-p 3)) ((1-p 0)*p 1) →
    ∃ t t' : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ ∀ b b', physicalGap p e e' b b' t t' ≤ 0

theorem certified_transport {B C : Region} {e e' : Bool} (eq : ∀ i, B i = C i)
    (h : Certified C e e') : Certified B e e' := by
  rwa [funext eq]

end KMeansCentered
