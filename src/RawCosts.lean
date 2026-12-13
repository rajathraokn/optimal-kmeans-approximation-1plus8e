import RawInitial

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansStageA KMeansChordObjective KMeansBundleClosing
open scoped BigOperators

theorem starting_atom (β q : Point ι) (i : ι) (p : ℚ) (bp : 0<β i) :
    p*(⌊q i⌋₊:ℚ)+(p/β i)*start β q i=p*q i := by
  dsimp [start]
  field_simp [bp.ne']
  ring
  all_goals dsimp only [remainder]
  all_goals ring

theorem initial_square_atom [LinearOrder ι] (t : MassTerm ι κ) (β q : Point ι)
    (bp : ∀ i,0<β i) (nn : ∀ i ∈ t.support,0≤q i) (w : 0≤t.weight) :
    let a := statistic t.support β q t.g t.center t.weight
    t.weight*(square (width β q) a.coeff a.shift a.indices).eval (start β q) ≤
      t.weight*(t.g*(∑ i ∈ t.support,q i)-t.center)^2+
      t.weight*(t.g^2*(∑ i ∈ t.support,q i)) := by
  dsimp only
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (statistic_initial t.support β q t.g t.center t.weight (fun i _ => bp i) nn) w

theorem RawObjective.starting_cost [LinearOrder ι] (J : RawObjective ι κ) (β q : Point ι)
    (bp : ∀ i,0<β i) (nn : ∀ t ∈ J.squares,∀ i ∈ t.support,0≤q i)
    (weights : ∀ t ∈ J.squares,0≤t.weight) :
    (aggregate (width β q) (markedBase (J.offset q) (J.slopes β))
      ((J.terms β q).map Marked.item)).eval (start β q) ≤ J.charge (fun _ => q)+J.noise q :=
  J.initial_bound β q (fun i p => starting_atom β q i p (bp i))
    (fun t ht => initial_square_atom t β q bp (nn t ht) (weights t ht))

#print axioms starting_atom
#print axioms RawObjective.starting_cost
end KMeansStarPlan
