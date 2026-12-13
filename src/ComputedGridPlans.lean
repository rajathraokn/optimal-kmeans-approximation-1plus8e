import ExplicitStageATable
import GridPlanSelectors

namespace KMeansLP
open KMeansHistory KMeansLinkedGrid KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces KMeansClipHandoff
open KMeansGridEstimator KMeansStageB KMeansGridHandoff KMeansNearestPieces
open scoped BigOperators

attribute [local instance] claudeLabelOrder

attribute [local instance high] claudeLabelDecEq

/-- Compute the count table and client plans directly from the restricted assignment. -/
def constructPlans {X : Type} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ)
    (W : Assignment (fun (j:C) (i:G) => d j i) k) (h : ℚ) (P : Parameters Δ h) :=
  let B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ
  let y := fun p : KMeansNearestPieces.Label X => heft p.2
  let rep := representative B.reps B.floorCost d P.M
  let near : X → Prop := fun j => ¬ (P.T^2*B.floorCost j < (farScale B d y (rep j))^2)
  let n := stageATable B d C Δ P near rep
  let Astar := fun s => retained (coordinates B.facilities B.reps B.owner) (fun e => n.activation e s) (clipped Δ (incomingCount (coordinates B.facilities B.reps B.owner) n.activation s))
  let tOf : X → X := fun s => if deficit B.unit B.owner y s = 0 then s else nearestOther B.reps d s
  let H : X → Finset (KMeansNearestPieces.Label X) := fun j =>
    B.facilities.filter (fun i => B.owner i = some (rep j) ∨ B.owner i = some (tOf (rep j)))
  let nearP : X → KMeansStageB.Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X) := fun j =>
    Plan.near (H j) ((B.unit j).filter (fun i => B.owner i ≠ none))
      (fun i => if i ∈ B.unit j ∧ B.owner i = none then 1/(Δ:ℚ) * (n.nominal (Id.direct i) : ℚ) else 0)
      ((2*P.M+(1+P.δ)*P.T)^2*B.floorCost j) P.ν
  let farP : X → KMeansStageB.Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X) := fun j =>
    Plan.far (B.facilities.image (claudeGroup B.owner)) (claudeGroup B.owner) (Sum.inl (rep j))
      (fun k => if k = Sum.inl (rep j) then 1/(Δ:ℚ) *
          ((Δ - clipped Δ (incomingCount (coordinates B.facilities B.reps B.owner) n.activation (rep j)) : ℕ) : ℚ)
        else 1/(Δ:ℚ) * ∑ e ∈ coordinates B.facilities B.reps B.owner with
          claudeStarGroup (nearestOther B.reps d) e = k, (Astar (rep j) e : ℚ))
      (Sum.elim (fun t => (unitRadius (B.bundle t) d j)^2) (fun i => (d j i.1)^2))
  let p : X → KMeansStageB.Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X) := fun j =>
    if near j then nearP j else farP j
  (n,p)

theorem constructPlans_spec {X : Type} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ)
    (dp : 0<Δ) (even : Even Δ)
    (W : Assignment (fun (j:C) (i:G) => d j i) k) (h : ℚ) (hp : 0<h) (h1 : h<1) (P : Parameters Δ h)
    (separated : ∀ i j,d i j=0 → i=j) (hard : ¬(C ⊆ G ∧ C.card≤k))
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j) (tri : ∀ i j k,d i j≤d i k+d j k) :
    let data := constructPlans d C G k Δ W h P
    GridStageFacts d C G k Δ h P W data.1 data.2 := by
  let B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ
  let y := fun p : KMeansNearestPieces.Label X => heft p.2
  have cn := hard_nonempty C G k hard
  obtain ⟨opened, one, _⟩ := opening_data d C G k W cn
  have fpos := (floor_init d C G k W h hp separated hard).1
  have dpos : 0 < P.δ := P.delta.1
  have pm : 0 < P.M := lt_of_lt_of_le (div_pos (by norm_num) P.delta.1) P.length.1
  have pt : 0 < P.T := lt_of_lt_of_le (by positivity) P.length.2
  obtain ⟨geo, _, _, positive, client, reps, _, _⟩ := construct_with_geometry C G d (extendZero G W.opening)
    (lpFloor d C G k W h) P.M P.δ P.γ (fun i hi => (opened i hi).1) one fpos.le diag sym nn tri dpos
    (by linarith [P.delta.2]) pm
  have geo' : Geometry C d P.M B := geo
  have yn : ∀ p ∈ B.facilities, 0 ≤ y p := fun p hp => (positive p hp).le
  have owns : ∀ t ∈ B.reps, pieces B.facilities B.owner (some t) = B.bundle t := fun t ht => (reps t ht).1
  have defEq : ∀ t ∈ B.reps, deficit B.unit B.owner y t = 1 - ∑ i ∈ B.bundle t, y i :=
    fun t ht => (reps t ht).2.1
  have defnn : ∀ t ∈ B.reps, 0 ≤ deficit B.unit B.owner y t := fun t ht => (reps t ht).2.2.1
  have defle : ∀ t ∈ B.reps, deficit B.unit B.owner y t ≤ 1/(P.δ*P.M)^2 := fun t ht => (reps t ht).2.2.2
  have unitS : ∀ j ∈ C, ∑ p ∈ B.unit j, y p = 1 := fun j hj => (client j hj).1
  have costS : ∀ j ∈ C, ∑ p ∈ B.unit j, (d j p.1)^2 * y p = B.cost j := fun j hj => (client j hj).2.1
  have chosen : ∀ t, B.bundle t = KMeansConcreteBundles.bundle B.reps d B.unit (fun a i => d a i.1) P.δ t :=
    fun _ => rfl
  have p0pos : 0 < 1-1/(P.δ*P.M) := P.mass
  have dm8 : 8 ≤ P.δ*P.M := by
    have := (div_le_iff₀ dpos).mp P.length.1
    linarith
  have inv1 : 1/(P.δ*P.M)^2 ≤ 1/(P.δ*P.M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have inv2 : 1/(P.δ*P.M) ≤ 1/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have massEq : ∀ t ∈ B.reps, mass B.facilities B.owner y t = 1 - deficit B.unit B.owner y t := by
    intro t ht
    unfold mass
    rw [owns t ht, defEq t ht]
    ring
  have low : ∀ t ∈ B.reps, 1-1/(P.δ*P.M) ≤ mass B.facilities B.owner y t := by
    intro t ht
    rw [massEq t ht]
    linarith [defle t ht]
  have mpos : ∀ t ∈ B.reps, 0 < mass B.facilities B.owner y t := fun t ht => p0pos.trans_le (low t ht)
  have small : ∀ t ∈ B.reps, deficit B.unit B.owner y t ≤ 1/2 := fun t ht => by linarith [defle t ht]
  have fl : ∀ j, 0 < B.floorCost j := fun j => fpos.trans_le (le_max_right _ _)
  let rep := representative B.reps B.floorCost d P.M
  have hrep (j) (hj : j ∈ C) := representative_spec B.reps B.floorCost d P.M j (client j hj).2.2
  let near : X → Prop := fun j => ¬ (P.T^2*B.floorCost j < (farScale B d y (rep j))^2)
  let n := stageATable B d C Δ P near rep
  obtain ⟨valid, sumA, penA, raw⟩ := stageATable_spec d C G k Δ dp W h hp (by linarith) P separated hard
    diag sym nn tri near rep (fun j hj nj => ⟨(hrep j hj).1, (hrep j hj).2.1, (hrep j hj).2.2, not_not.mp nj⟩)
  have valid' : n.valid (coordinates B.facilities B.reps B.owner) (targets B.reps B.unit B.owner)
      (fun e => (Δ:ℚ)*wt B.unit B.owner y P.γ e) := valid
  have unitsY : ∀ t, ∀ i ∈ B.unit t, 0 ≤ y i := fun t i hi => yn i (geo.units_in t hi)
  have zeroA : ∀ s ∈ B.reps, deficit B.unit B.owner y s = 0 →
      incomingCount (coordinates B.facilities B.reps B.owner) n.activation s = 0 := by
    intro s _ z
    exact Finset.sum_eq_zero (claude_zero_activation B.facilities B.reps B.unit B.owner y P.γ Δ n s valid'
      (unitsY s) z)
  let Astar := fun s => retained (coordinates B.facilities B.reps B.owner) (fun e => n.activation e s) (clipped Δ (incomingCount (coordinates B.facilities B.reps B.owner) n.activation s))
  have hAstar (s : X) := retained_spec (coordinates B.facilities B.reps B.owner)
      (fun e => n.activation e s) (clipped Δ (incomingCount (coordinates B.facilities B.reps B.owner) n.activation s))
      (min_le_left _ _)
  let tOf : X → X := fun s => if deficit B.unit B.owner y s = 0 then s else nearestOther B.reps d s
  let H : X → Finset (KMeansNearestPieces.Label X) := fun j =>
    B.facilities.filter (fun i => B.owner i = some (rep j) ∨ B.owner i = some (tOf (rep j)))
  let nearP : X → KMeansStageB.Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X) := fun j =>
    Plan.near (H j) ((B.unit j).filter (fun i => B.owner i ≠ none))
      (fun i => if i ∈ B.unit j ∧ B.owner i = none then 1/(Δ:ℚ) * (n.nominal (Id.direct i) : ℚ) else 0)
      ((2*P.M+(1+P.δ)*P.T)^2*B.floorCost j) P.ν
  let farP : X → KMeansStageB.Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X) := fun j =>
    Plan.far (B.facilities.image (claudeGroup B.owner)) (claudeGroup B.owner) (Sum.inl (rep j))
      (fun k => if k = Sum.inl (rep j) then 1/(Δ:ℚ) *
          ((Δ - clipped Δ (incomingCount (coordinates B.facilities B.reps B.owner) n.activation (rep j)) : ℕ) : ℚ)
        else 1/(Δ:ℚ) * ∑ e ∈ coordinates B.facilities B.reps B.owner with
          claudeStarGroup (nearestOther B.reps d) e = k, (Astar (rep j) e : ℚ))
      (Sum.elim (fun t => (unitRadius (B.bundle t) d j)^2) (fun i => (d j i.1)^2))
  let p : X → KMeansStageB.Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X) := fun j =>
    if near j then nearP j else farP j
  let obj := fun j : X => if near j then
      nearObjective (B.unit j) B.facilities B.reps B.unit B.owner y (fun p => (d j p.1)^2) (1/(Δ:ℚ))
        (1-1/(P.δ*P.M)) ((2*P.M+(1+P.δ)*P.T)^2*B.floorCost j) P.ν
    else farObjective B.facilities B.reps B.unit B.owner y (fun p => (d j p.1)^2)
        (supplierPrice (fun p => (d j p.1)^2) (fun t => (unitRadius (B.bundle t) d j)^2)
          (nearestOther B.reps d)) (rep j) (1/(Δ:ℚ)) (1-1/(P.δ*P.M))
  have per : ∀ j ∈ C, weightsValid (p j) ∧
      supplied B.facilities (blocks B.facilities B.reps B.owner) (1/(Δ:ℚ))
        (handoff B.facilities B.owner y Δ (fun i => n.opening (Id.direct i))
          (incomingCount (coordinates B.facilities B.reps B.owner) n.activation)) (fun i => (d j i.1)^2) (p j) ∧
      startClient B.facilities (1/(Δ:ℚ))
        (handoff B.facilities B.owner y Δ (fun i => n.opening (Id.direct i))
          (incomingCount (coordinates B.facilities B.reps B.owner) n.activation)) (fun i => (d j i.1)^2) (p j) ≤
        (obj j).charge (fun m i => (n.observe (targets B.reps B.unit B.owner) m i : ℚ)) := by
    intro j hj
    obtain ⟨hs, _, hd⟩ := hrep j hj
    by_cases nj : near j
    · have pj : p j = nearP j := ite_eq_left nj
      have oj : obj j = nearObjective (B.unit j) B.facilities B.reps B.unit B.owner y (fun p => (d j p.1)^2)
          (1/(Δ:ℚ)) (1-1/(P.δ*P.M)) ((2*P.M+(1+P.δ)*P.T)^2*B.floorCost j) P.ν := ite_eq_left nj
      rw [pj, oj]
      obtain ⟨_, _, wn, wsum, unitA⟩ := near_overlap (B.unit j) B.facilities B.reps B.owner y
        (deficit B.unit B.owner y) (1-1/(P.δ*P.M)) p0pos (geo.units_in j) yn (fun i _ => geo.maps i)
        (unitS j hj) (fun s hs => massEq s hs) low
      have htS : tOf (rep j) ∈ B.reps := by
        simp only [tOf]
        split
        · exact hs
        · exact claude_nearest_mem _ _ _ hs
      have case : (tOf (rep j) = rep j ∧
          incomingCount (coordinates B.facilities B.reps B.owner) n.activation (rep j) = 0) ∨
          tOf (rep j) ≠ rep j := by
        by_cases dz : deficit B.unit B.owner y (rep j) = 0
        · left
          exact ⟨ite_eq_left dz, zeroA _ hs dz⟩
        · right
          have ht : tOf (rep j) = nearestOther B.reps d (rep j) := ite_eq_right dz
          rw [ht]
          have ne : (outside B.unit B.owner (rep j)).Nonempty := by
            by_contra empty
            apply dz
            unfold deficit
            rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.sum_empty]
          obtain ⟨q0, hq0⟩ := ne
          obtain ⟨many, _⟩ := outside_gap B d P.δ (rep j) q0 (chosen _) (owns _ hs) hq0
          exact (nearest_other B.reps d (rep j) many).2.1
      have nearc : (farScale B d y (rep j))^2 ≤ P.T^2*B.floorCost j := not_lt.mp nj
      exact claude_near_plan (B.unit j) B.facilities B.reps B.unit B.owner y (fun i => (d j i.1)^2) P.γ
        (1-1/(P.δ*P.M)) ((2*P.M+(1+P.δ)*P.T)^2*B.floorCost j) P.ν Δ dp even n (H j) (geo.units_in j)
        (fun i _ => geo.maps i) yn low p0pos (fun _ _ => sq_nonneg _) valid' wn wsum small unitA
        (Finset.filter_subset _ _) (claude_backup_whole _ _ _ _ _)
        (claude_backup_mass B.facilities B.reps B.owner y Δ dp even _ _ mpos (rep j) (tOf (rep j)) hs htS case)
        (fun i hi => claude_backup_price B d C P.M P.T P.δ (B.floorCost j) geo' y j (rep j) hs dpos.le pt.le
          pm.le (fl j).le nn sym tri chosen owns hd nearc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
        (mul_nonneg (sq_nonneg _) (fl j).le) P.smooth.1
    · have pj : p j = farP j := ite_eq_right nj
      have oj : obj j = farObjective B.facilities B.reps B.unit B.owner y (fun p => (d j p.1)^2)
          (supplierPrice (fun p => (d j p.1)^2) (fun t => (unitRadius (B.bundle t) d j)^2)
            (nearestOther B.reps d)) (rep j) (1/(Δ:ℚ)) (1-1/(P.δ*P.M)) := ite_eq_right nj
      rw [pj, oj]
      have selfNear : nearestOther B.reps d (rep j) = rep j → deficit B.unit B.owner y (rep j) = 0 := by
        intro self
        have no := claude_nearest_self B.reps d (rep j) self
        unfold deficit
        apply Finset.sum_eq_zero
        intro i hi
        obtain ⟨inU, ne⟩ := Finset.mem_filter.mp hi
        have hb : i ∈ B.bundle (rep j) := by
          rw [chosen, KMeansConcreteBundles.bundle, ite_eq_right no]
          exact inU
        rw [← owns _ hs] at hb
        exact absurd (Finset.mem_filter.mp hb).2 ne
      exact claude_far_plan B.facilities B.reps B.unit B.owner y (fun i => (d j i.1)^2)
        (fun t => (unitRadius (B.bundle t) d j)^2) (nearestOther B.reps d) P.γ (1-1/(P.δ*P.M)) Δ dp even n
        (rep j) hs (Astar (rep j)) (fun i _ => geo.maps i) yn low p0pos (fun _ _ => sq_nonneg _) valid'
        (fun t ht => claude_nearest_mem _ _ _ ht)
        (fun t ht i hi => by
          rw [owns t ht] at hi
          exact pow_le_pow_left₀ (nn _ _) (radius_inside _ _ _ _ hi) 2)
        (fun _ => sq_nonneg _)
        (claude_self_free B.facilities B.reps B.unit B.owner y P.γ Δ n (rep j) (nearestOther B.reps d) valid'
          (unitsY _) selfNear)
        (hAstar (rep j)).1 (hAstar (rep j)).2
  change GridStageFacts d C G k Δ h P W n p
  unfold GridStageFacts
  refine ⟨?_, raw, ?_, fun j hj => (per j hj).1, fun j hj => (per j hj).2.1, ?_⟩
  · intro i hi
    obtain ⟨hiF, hio⟩ := Finset.mem_filter.mp hi
    have dm : Id.direct i ∈ coordinates B.facilities B.reps B.owner := claude_direct_mem _ _ _ i hiF hio
    have op : n.opening (Id.direct i) ≤ ⌈(Δ:ℚ)*wt B.unit B.owner y P.γ (Id.direct i)⌉₊ := (valid' _ dm).1
    have piece := claude_piece_facts C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ opened one i hiF
    have hle : (Δ:ℚ)*wt B.unit B.owner y P.γ (Id.direct i) ≤ (Δ:ℚ) := by
      have h2 : y i ≤ 1 := piece.2
      have h3 : (0:ℚ) ≤ Δ := by positivity
      simp only [wt]
      nlinarith
    exact op.trans (Nat.ceil_le.mpr (by exact_mod_cast hle))
  · change 4*(∑ s ∈ B.reps, ((incomingCount (coordinates B.facilities B.reps B.owner) n.activation s : ℚ)/Δ -
        (1+P.γ)*deficit B.unit B.owner y s)^2) ≤ P.γ*(∑ s ∈ B.reps, deficit B.unit B.owner y s)
    by_cases c0 : ∑ s ∈ B.reps, deficit B.unit B.owner y s = 0
    · have allz : ∀ s ∈ B.reps, deficit B.unit B.owner y s = 0 := (Finset.sum_eq_zero_iff_of_nonneg defnn).mp c0
      have z : ∀ s ∈ B.reps, ((incomingCount (coordinates B.facilities B.reps B.owner) n.activation s:ℚ)/Δ -
          (1+P.γ)*deficit B.unit B.owner y s)^2 = 0 := by
        intro s hs
        rw [zeroA s hs (allz s hs), allz s hs]
        simp
      rw [c0, Finset.sum_eq_zero z]
      simp
    · have pb := penA c0
      have hBr : prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ = B := rfl
      have hyr : (fun p : KMeansNearestPieces.Label X => heft p.2) = y := rfl
      rw [hBr, hyr] at pb
      change (penaltyObjective B.facilities B.reps B.unit B.owner y P.γ (1/(Δ:ℚ))).charge
        (fun m i => (n.observe (targets B.reps B.unit B.owner) m i : ℚ)) <
        (P.γ * ∑ s ∈ B.reps, deficit B.unit B.owner y s)/2 at pb
      simp only [penaltyObjective, RawObjective.charge, List.map_nil, List.sum_nil, zero_add, add_zero,
        List.map_map, Function.comp_def, sorted_sum] at pb
      simp only [claude_target_sum B.facilities B.reps B.unit B.owner n _ valid'] at pb
      have e : ∑ s ∈ B.reps, 4*(1/(Δ:ℚ) * (incomingCount (coordinates B.facilities B.reps B.owner) n.activation s:ℚ) -
          (1+P.γ)*deficit B.unit B.owner y s)^2 =
          4*∑ s ∈ B.reps, ((incomingCount (coordinates B.facilities B.reps B.owner) n.activation s:ℚ)/Δ -
            (1+P.γ)*deficit B.unit B.owner y s)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [one_div_mul_eq_div]
      have C0n : 0 ≤ ∑ s ∈ B.reps, deficit B.unit B.owner y s := Finset.sum_nonneg defnn
      have gn : 0 ≤ P.γ := P.boost.1.le
      have m := mul_nonneg gn C0n
      linarith
  · change (∑ j ∈ C, startClient B.facilities (1/(Δ:ℚ))
        (handoff B.facilities B.owner y Δ (fun i => n.opening (Id.direct i))
          (incomingCount (coordinates B.facilities B.reps B.owner) n.activation)) (fun i => (d j i.1)^2) (p j)) ≤ _
    have total : (∑ j ∈ C, startClient B.facilities (1/(Δ:ℚ))
        (handoff B.facilities B.owner y Δ (fun i => n.opening (Id.direct i))
          (incomingCount (coordinates B.facilities B.reps B.owner) n.activation)) (fun i => (d j i.1)^2) (p j)) ≤
        ∑ j ∈ C, (obj j).charge (fun m i => (n.observe (targets B.reps B.unit B.owner) m i : ℚ)) :=
      Finset.sum_le_sum (fun j hj => (per j hj).2.2)
    have sumA' : (∑ j ∈ C, (obj j).charge (fun m i => (n.observe (targets B.reps B.unit B.owner) m i : ℚ))) ≤
        (1+h/2)*∑ j ∈ C, B.floorCost j := sumA
    have e : ∑ j ∈ C, B.floorCost j = ∑ j ∈ C, max (fraction d C G k W j) (lpFloor d C G k W h) := rfl
    have nn' : 0 ≤ ∑ j ∈ C, B.floorCost j := Finset.sum_nonneg (fun j _ => (fl j).le)
    rw [← e]
    nlinarith

#print axioms constructPlans_spec
end KMeansLP
