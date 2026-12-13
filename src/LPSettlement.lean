import LPGridStart
import SettledBudget

namespace KMeansLP
open KMeansHistory KMeansLinkedGrid KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces
open KMeansChordObjective KMeansSignedGrid KMeansStageA KMeansClipHandoff
open scoped BigOperators
variable {X : Type*} [LinearOrder X]
local instance : LinearOrder (KMeansNearestPieces.Label X) := labelOrder
local instance (priority := high) : DecidableEq (KMeansNearestPieces.Label X) := (labelOrder (X:=X)).toDecidableEq
local notation "I" => Id (KMeansNearestPieces.Label X) X

theorem positive_weights [LinearOrder ι] [LinearOrder κ]
    (F : Finset ι) (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (y : Point ι) (γ : ℚ) (hp : 0≤γ) (mass : ∀ i ∈ F,0≤y i) (sub : ∀ s ∈ S,unit s ⊆ F)
    (e : Id ι κ) (he : e ∈ coordinates F S owner) : 0≤wt unit owner y γ e := by
  rcases Finset.mem_union.mp he with group|extra
  · rcases Finset.mem_union.mp group with direct|pair
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp direct
      exact mass i (Finset.mem_filter.mp hi).1
    · obtain ⟨⟨s,t⟩,hp,rfl⟩ := Finset.mem_map.mp pair
      apply Finset.sum_nonneg
      intro i hi
      exact mass i (sub s (Finset.mem_product.mp hp).1 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp extra
    exact mul_nonneg hp (Finset.sum_nonneg (fun i hi => mass i (sub s hs (Finset.mem_filter.mp hi).1)))

/-- Starting with the actual restricted assignment, return a valid integer
table jointly satisfying the raw opening budget and the marked cost guarantee.
The requested marked objective may be selected after viewing the LP pieces. -/
theorem lp_settled (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ) (dp : 0<Δ)
    (W : Assignment (fun (j:C) (i:G) => d j i) k) (h : ℚ) (hp : 0<h) (P : Parameters Δ h)
    (separated : ∀ i j,d i j=0 → i=j) (hard : ¬(C ⊆ G ∧ C.card≤k))
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j)
    (tri : ∀ i j k,d i j≤d i k+d j k) :
    let floor := lpFloor d C G k W h
    let B := prepare C G d (extendZero G W.opening) floor P.M P.δ
    let y := fun p : KMeansNearestPieces.Label X => heft p.2
    let E := coordinates B.facilities B.reps B.owner
    let D := targets B.reps B.unit B.owner
    let β := weight (signed B.reps B.unit B.owner)
    let q := fun i => (Δ:ℚ)*wt B.unit B.owner y P.γ i
    ∀ (c : ℚ) (lin : List (Marked X (I × ℚ))) (ts : List (Marked X (Term I))),
      (∀ t ∈ lin,t.item.1 ∈ E) → (∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ E) →
      (∀ t ∈ ts,0≤t.item.weight ∧ t.item.indices.Nodup ∧ ∀ i ∈ t.item.indices,∀ j ∈ t.item.indices,
        0≤t.item.coeff i*t.item.coeff j) →
      ∃ n : Counts I X,n.valid E D q ∧ markedValue c lin ts (n.coordinate D β q) ≤
        (aggregate (width β q) (markedBase c lin) (ts.map Marked.item)).eval (start β q) ∧
        rawMass B.facilities B.reps B.owner Δ (fun i => n.opening (.direct i)) (incomingCount E n.activation) ≤
          k-P.γ*(∑ s ∈ B.reps,deficit B.unit B.owner y s)+3/Δ := by
  let floor := lpFloor d C G k W h
  let B := prepare C G d (extendZero G W.opening) floor P.M P.δ
  let y := fun p : KMeansNearestPieces.Label X => heft p.2
  obtain ⟨opened,one,cap⟩ := opening_data d C G k W (hard_nonempty C G k hard)
  have fpos := (floor_init d C G k W h hp separated hard).1
  have pm : 0<P.M := lt_of_lt_of_le (div_pos (by norm_num) P.delta.1) P.length.1
  obtain ⟨geo,_,mass,positive,client,_⟩ := construct_with_geometry C G d (extendZero G W.opening)
    floor P.M P.δ P.γ (fun i hi => (opened i hi).1) one fpos.le diag sym nn tri
    P.delta.1 (by linarith only [P.delta.2]) pm
  dsimp only
  intro c lin ts lsub ssub valid
  have wtpos := positive_weights B.facilities B.reps B.unit B.owner y P.γ P.boost.1.le
    (fun i hi => (positive i hi).le) (fun s _ => geo.units_in s)
  exact settled_budget B.facilities B.reps B.unit B.owner y P.γ Δ k dp (mass.le.trans cap)
    (fun s _ => geo.units_in s) geo.bundle_in (fun s hs => (client s (geo.reps_in hs)).1)
    (fun i _ => geo.maps i) wtpos c lin ts lsub ssub valid

#print axioms lp_settled
end KMeansLP
