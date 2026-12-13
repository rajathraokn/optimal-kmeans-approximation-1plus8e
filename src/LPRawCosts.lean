import LPSettlement
import RawCosts

namespace KMeansLP
open KMeansHistory KMeansLinkedGrid KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces
open KMeansChordObjective KMeansSignedGrid KMeansStageA KMeansClipHandoff
open scoped BigOperators
variable {X : Type*} [LinearOrder X]
local instance : LinearOrder (KMeansNearestPieces.Label X) := labelOrder
local instance (priority := high) : DecidableEq (KMeansNearestPieces.Label X) := (labelOrder (X:=X)).toDecidableEq
local notation "I" => Id (KMeansNearestPieces.Label X) X

theorem lp_raw_costs (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ) (dp : 0<Δ)
    (W : Assignment (fun (j:C) (i:G) => d j i) k) (h : ℚ) (hp : 0<h) (P : Parameters Δ h)
    (separated : ∀ i j,d i j=0 → i=j) (hard : ¬(C ⊆ G ∧ C.card≤k))
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j)
    (tri : ∀ i j k,d i j≤d i k+d j k) :
    let B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ
    let y := fun p : KMeansNearestPieces.Label X => heft p.2
    let E := coordinates B.facilities B.reps B.owner
    let D := targets B.reps B.unit B.owner
    let q := fun i => (Δ:ℚ)*wt B.unit B.owner y P.γ i
    ∀ J : RawObjective I X,(∀ t ∈ J.linear,t.item.1 ∈ E) →
      (∀ t ∈ J.squares,t.support ⊆ E ∧ 0≤t.g ∧ 0≤t.weight) →
      ∃ n : Counts I X,n.valid E D q ∧
        J.charge (fun m i => (n.observe D m i:ℚ))≤J.charge (fun _ => q)+J.noise q ∧
        rawMass B.facilities B.reps B.owner Δ (fun i => n.opening (.direct i)) (incomingCount E n.activation) ≤
          k-P.γ*(∑ s ∈ B.reps,deficit B.unit B.owner y s)+3/Δ := by
  let B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ
  let y := fun p : KMeansNearestPieces.Label X => heft p.2
  let E := coordinates B.facilities B.reps B.owner
  let D := targets B.reps B.unit B.owner
  let β := weight (signed B.reps B.unit B.owner)
  let q := fun i => (Δ:ℚ)*wt B.unit B.owner y P.γ i
  have bp (i : I) := weight_pos (signed B.reps B.unit B.owner) i
  obtain ⟨opened,one,_⟩ := opening_data d C G k W (hard_nonempty C G k hard)
  obtain ⟨geo,_,_,positive,_⟩ := construct_with_geometry C G d (extendZero G W.opening) _ P.M P.δ P.γ
    (fun i hi => (opened i hi).1) one (floor_init d C G k W h hp separated hard).1.le diag sym nn tri
    P.delta.1 (by linarith only [P.delta.2]) (lt_of_lt_of_le (div_pos (by norm_num) P.delta.1) P.length.1)
  have nonneg (i : I) (hi : i ∈ E) : 0≤q i := mul_nonneg (Nat.cast_nonneg _) (positive_weights B.facilities
    B.reps B.unit B.owner y P.γ P.boost.1.le (fun j hj => (positive j hj).le) (fun s _ => geo.units_in s) i hi)
  dsimp only
  intro J lin sq
  obtain ⟨n,ok,cost,raw⟩ := lp_settled d C G k Δ dp W h hp P separated hard diag sym nn tri
    (J.offset q) (J.slopes β) (J.terms β q) (by
      intro t ht
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
      exact lin l hl) (by
      intro t ht i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact (sq a ha).1 ((Finset.mem_sort _).mp hi)) (by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact statistic_valid a.support β q _ _ _ (sq a ha).2.1 (sq a ha).2.2 (fun i _ => bp i))
  refine ⟨n,ok,?_,raw⟩
  rw [← J.represented D β q n bp]
  exact cost.trans (J.starting_cost β q bp (fun t ht i hi => nonneg i ((sq t ht).1 hi))
    (fun t ht => (sq t ht).2.2))

#print axioms lp_raw_costs
end KMeansLP
