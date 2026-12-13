import ActivationMass
import FrozenStageA

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansFrozenStageA KMeansSpecialStar
open scoped BigOperators
variable [LinearOrder ι] [LinearOrder κ]

/-- At every target of the star, issue its integral part and add one at
the chosen cyclic window. Non-targets receive zero. -/
def issued (D W : Finset κ) (m : ℕ) (s : κ) :=
  (if s ∈ D then m else 0)+(if s ∈ W then 1 else 0)

theorem issued_total (S D W : Finset κ) (m : ℕ) (ds : D ⊆ S) (wd : W ⊆ D) :
    (∑ s ∈ S, (issued D W m s:ℚ))=(D.card:ℚ)*m+W.card := by
  have filterEq (A : Finset κ) (sub : A ⊆ S) : S.filter (· ∈ A)=A := by
    ext i
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun hi => sub hi)
  simp only [issued,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Finset.sum_add_distrib,
    ← Finset.sum_filter,filterEq D ds,filterEq W (wd.trans ds),Finset.sum_const,nsmul_eq_mul,mul_one]

def labelledWindow (D : Finset κ) (W : Finset (Fin D.card)) :=
  W.map (D.orderEmbOfFin rfl).toEmbedding

theorem labelledWindow_subset (D : Finset κ) (W : Finset (Fin D.card)) : labelledWindow D W ⊆ D := by
  intro s hs
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
  exact D.orderEmbOfFin_mem rfl i

/-- Each nonspecial star contributes its planned signed count exactly. -/
theorem whole_net (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (e : Id ι κ) (m : ℕ) (sub : targets S unit owner e ⊆ S) :
    flag e*(m:ℚ)-(∑ s ∈ S,(issued (targets S unit owner e) ∅ m s:ℚ))=
      signed S unit owner e*m := by
  rw [issued_total _ _ _ _ sub (Finset.empty_subset _)]
  simp [signed,sub_mul]

/-- GP.16 hands the very same minimizing outcome to both the cost
estimator and the count calculation, with targets in the original type. -/
theorem settle_counts (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (e : Id ι κ) (sub : targets S unit owner e ⊆ S)
    [NeZero (targets S unit owner e).card] (u y : Point (Id ι κ)) (m : ℕ) (ξ c : ℚ)
    (lo : 0<ξ) (hi : ξ<1) (linear : List (Linear (Id ι κ) (targets S unit owner e).card))
    (squares : List (Square (Id ι κ) (targets S unit owner e).card)) (frac : y e=u e*ξ)
    (nd : ∀ s ∈ squares,s.term.indices.Nodup)
    (ends : ∀ s ∈ squares,∀ i ∈ s.term.indices,i≠e → y i=0 ∨ y i=u i) :
    let D := targets S unit owner e
    let z := settle ξ (frozen ξ c (atoms e u y linear squares))
    let W := labelledWindow D (window D.card (length ξ D.card z.1) z.2.1)
    realized e u y ξ c linear squares z.1 z.2.1 z.2.2≤
        (KMeansChordObjective.aggregate u (base c linear) (squares.map Square.term)).eval y ∧
      flag e*((m+1:ℕ):ℚ)-(∑ s ∈ S,(issued D W m s:ℚ))-signed S unit owner e*(m+ξ)<2 := by
  let D := targets S unit owner e
  let z := settle ξ (frozen ξ c (atoms e u y linear squares))
  let w := window D.card (length ξ D.card z.1) z.2.1
  have f : flag e≤1 := by cases e <;> norm_num [flag]
  obtain ⟨cost,_,raw⟩ := settle_stage_a e u y ξ c (flag e) lo hi f linear squares frac nd ends
  refine ⟨cost,?_⟩
  rw [issued_total _ _ _ _ sub (labelledWindow_subset D w)]
  simp only [labelledWindow,Finset.card_map,Nat.cast_add,Nat.cast_one,signed]
  change flag e*(m+1)-((D.card:ℚ)*m+w.card)-(flag e-D.card)*(m+ξ)<2
  change flag e*(1-ξ)+(D.card:ℚ)*ξ-w.card<2 at raw
  linarith only [raw]

#print axioms settle_counts
end KMeansStarPlan
