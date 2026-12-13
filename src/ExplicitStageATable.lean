import ClaudeParallelGridConstruction

/-! Follow the executable Stage A settlement through the count budget,
the restricted LP and the combined client and penalty objective. -/
namespace KMeansStarPlan
open KMeansLinkedGrid KMeansChordObjective KMeansSignedGrid KMeansStageA KMeansClipHandoff
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
local notation "I" => Id ι κ
theorem explicit_settled_budget (F : Finset ι) (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (y : Point ι) (γ : ℚ) (Δ k : ℕ) (dp : 0<Δ)
    (cap : ∑ i ∈ F,y i≤k) (contained : ∀ s ∈ S,unit s ⊆ F)
    (bundle : ∀ s ∈ S,pieces F owner (some s) ⊆ unit s) (one : ∀ s ∈ S,∑ i ∈ unit s,y i=1)
    (maps : ∀ i ∈ F,owner i ∈ S.insertNone)
    (nonneg : ∀ e ∈ coordinates F S owner,0≤wt unit owner y γ e)
    (c : ℚ) (lin : List (Marked κ (I × ℚ))) (ts : List (Marked κ (Term I)))
    (lsub : ∀ t ∈ lin,t.item.1 ∈ coordinates F S owner)
    (ssub : ∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ coordinates F S owner)
    (valid : ∀ t ∈ ts,0≤t.item.weight ∧ t.item.indices.Nodup ∧
      ∀ i ∈ t.item.indices,∀ j ∈ t.item.indices,0≤t.item.coeff i*t.item.coeff j) :
    let E := coordinates F S owner
    let D := targets S unit owner
    let β := weight (signed S unit owner)
    let q := fun i => (Δ:ℚ)*wt unit owner y γ i
    let n := settledTable E S unit owner q c lin ts
    n.valid E D q ∧
      markedValue c lin ts (n.coordinate D β q) ≤
          (aggregate (width β q) (markedBase c lin) (ts.map Marked.item)).eval (start β q) ∧
      rawMass F S owner Δ (fun i => n.opening (.direct i)) (incomingCount E n.activation) ≤
          k-γ*(∑ s ∈ S,deficit unit owner y s)+3/Δ := by
  let E := coordinates F S owner
  let q := fun i => (Δ:ℚ)*wt unit owner y γ i
  have dn : (0:ℚ)<Δ := by exact_mod_cast dp
  let n := settledTable E S unit owner q c lin ts
  obtain ⟨validCounts,cost,counts⟩ := settled_spec E S unit owner q c lin ts
    (fun i hi => mul_nonneg dn.le (nonneg i hi)) (coordinate_targets F S unit owner) lsub ssub valid
  refine ⟨validCounts,cost,?_⟩
  have raw := activation_raw_bound F S unit owner y γ Δ dp n.opening n.activation (markedBase c lin) (ts.map Marked.item)
    contained bundle one maps nonneg (fun _ _ _ _ _ h => False.elim (List.not_mem_nil h)) (by
      intro t ht
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ht
      exact valid m hm) counts
  change rawMass F S owner Δ _ _ ≤ _
  exact raw.le.trans (by linarith only [cap,show 3*(1/(Δ:ℚ))=3/Δ by ring])
end KMeansStarPlan
namespace KMeansLP
open KMeansHistory KMeansLinkedGrid KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces
open KMeansChordObjective KMeansSignedGrid KMeansStageA KMeansClipHandoff
open scoped BigOperators
section
variable {X : Type*} [LinearOrder X]
attribute [local instance] claudeLabelOrder
attribute [local instance high] claudeLabelDecEq
local notation "I" => Id (KMeansNearestPieces.Label X) X
theorem explicit_lp_settled (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ) (dp : 0<Δ)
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
      let n := settledTable E B.reps B.unit B.owner q c lin ts
      n.valid E D q ∧ markedValue c lin ts (n.coordinate D β q) ≤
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
  exact explicit_settled_budget B.facilities B.reps B.unit B.owner y P.γ Δ k dp (mass.le.trans cap)
    (fun s _ => geo.units_in s) geo.bundle_in (fun s hs => (client s (geo.reps_in hs)).1)
    (fun i _ => geo.maps i) wtpos c lin ts lsub ssub valid
def rawTable (B : Setup X) (q : Point I) (J : RawObjective I X) : Counts I X :=
  let β := weight (signed B.reps B.unit B.owner)
  settledTable (coordinates B.facilities B.reps B.owner) B.reps B.unit B.owner q
    (J.offset q) (J.slopes β) (J.terms β q)
theorem explicit_raw_costs (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ) (dp : 0<Δ)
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
      let n := rawTable B q J
      n.valid E D q ∧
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
  let n := rawTable B q J
  obtain ⟨ok,cost,raw⟩ := explicit_lp_settled d C G k Δ dp W h hp P separated hard diag sym nn tri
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
  refine ⟨ok,?_,raw⟩
  rw [← J.represented D β q n bp]
  exact cost.trans (J.starting_cost β q bp (fun t ht i hi => nonneg i ((sq t ht).1 hi))
    (fun t ht => (sq t ht).2.2))
end
attribute [local instance] claudeLabelOrder
attribute [local instance high] claudeLabelDecEq
def stageATable {X : Type} [LinearOrder X] (B : Setup X) (d : X → X → ℚ) (C : Finset X)
    (Δ : ℕ) {h : ℚ} (P : Parameters Δ h) (near : X → Prop) [DecidablePred near] (rep : X → X) :=
    let y := fun p : KMeansNearestPieces.Label X => heft p.2
    let q := fun e => (Δ:ℚ)*wt B.unit B.owner y P.γ e
    let C0 := ∑ s ∈ B.reps, deficit B.unit B.owner y s
    let obj := fun j : X => if near j then
        nearObjective (B.unit j) B.facilities B.reps B.unit B.owner y (fun p => (d j p.1)^2) (1/(Δ:ℚ))
          (1-1/(P.δ*P.M)) ((2*P.M+(1+P.δ)*P.T)^2*B.floorCost j) P.ν
      else farObjective B.facilities B.reps B.unit B.owner y (fun p => (d j p.1)^2)
          (supplierPrice (fun p => (d j p.1)^2) (fun t => (unitRadius (B.bundle t) d j)^2)
            (nearestOther B.reps d)) (rep j) (1/(Δ:ℚ)) (1-1/(P.δ*P.M))
    let pen := penaltyObjective B.facilities B.reps B.unit B.owner y P.γ (1/(Δ:ℚ))
  let J := claudeAdd (claudeScale (1/∑ j ∈ C, B.floorCost j) (claudeSum (C.sort (· ≤ ·)) obj))
    (claudeScale (if C0 = 0 then 0 else 4/(P.γ*C0)) pen)
  rawTable B q J
theorem stageATable_spec {X : Type} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ) (dp : 0<Δ)
    (W : Assignment (fun (j:C) (i:G) => d j i) k) (h : ℚ) (hp : 0<h) (h2 : h<2) (P : Parameters Δ h)
    (separated : ∀ i j,d i j=0 → i=j) (hard : ¬(C ⊆ G ∧ C.card≤k))
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j) (tri : ∀ i j k,d i j≤d i k+d j k)
    (near : X → Prop) [DecidablePred near] (rep : X → X) :
    let B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ
    let y := fun p : KMeansNearestPieces.Label X => heft p.2
    let E := coordinates B.facilities B.reps B.owner
    let D := targets B.reps B.unit B.owner
    let q := fun e => (Δ:ℚ)*wt B.unit B.owner y P.γ e
    let C0 := ∑ s ∈ B.reps, deficit B.unit B.owner y s
    let obj := fun j : X => if near j then
        nearObjective (B.unit j) B.facilities B.reps B.unit B.owner y (fun p => (d j p.1)^2) (1/(Δ:ℚ))
          (1-1/(P.δ*P.M)) ((2*P.M+(1+P.δ)*P.T)^2*B.floorCost j) P.ν
      else farObjective B.facilities B.reps B.unit B.owner y (fun p => (d j p.1)^2)
          (supplierPrice (fun p => (d j p.1)^2) (fun t => (unitRadius (B.bundle t) d j)^2)
            (nearestOther B.reps d)) (rep j) (1/(Δ:ℚ)) (1-1/(P.δ*P.M))
    let pen := penaltyObjective B.facilities B.reps B.unit B.owner y P.γ (1/(Δ:ℚ))
    (∀ j ∈ C, ¬ near j → rep j ∈ B.reps ∧ B.floorCost (rep j) ≤ B.floorCost j ∧
      (d (rep j) j)^2 ≤ 4*P.M^2*B.floorCost j ∧ P.T^2*B.floorCost j < (farScale B d y (rep j))^2) →
    let n := stageATable B d C Δ P near rep
    n.valid E D q ∧
      (∑ j ∈ C, (obj j).charge (fun m i => (n.observe D m i:ℚ))) ≤ (1+h/2)*∑ j ∈ C, B.floorCost j ∧
      (C0 ≠ 0 → pen.charge (fun m i => (n.observe D m i:ℚ)) < P.γ*C0/2) ∧
      rawMass B.facilities B.reps B.owner Δ (fun i => n.opening (.direct i)) (incomingCount E n.activation) ≤
        k-P.γ*C0+3/Δ := by
  intro B y E D q C0 obj pen farOK
  have cn := hard_nonempty C G k hard
  obtain ⟨opened, one, _⟩ := opening_data d C G k W cn
  have fpos := (floor_init d C G k W h hp separated hard).1
  have dpos : 0 < P.δ := P.delta.1
  have pm : 0 < P.M := lt_of_lt_of_le (div_pos (by norm_num) P.delta.1) P.length.1
  obtain ⟨geo, _, _, positive, _, _, _, _⟩ := construct_with_geometry C G d (extendZero G W.opening)
    (lpFloor d C G k W h) P.M P.δ P.γ (fun i hi => (opened i hi).1) one fpos.le diag sym nn tri dpos
    (by linarith [P.delta.2]) pm
  have yn : ∀ p ∈ B.facilities, 0 ≤ y p := fun p hp => (positive p hp).le
  have p0pos : 0 < 1-1/(P.δ*P.M) := P.mass
  have hν : 0 < P.ν := P.smooth.1
  have hg : 0 ≤ 1/(Δ:ℚ) := by positivity
  have fl : ∀ j, 0 < B.floorCost j := fun j => fpos.trans_le (le_max_right _ _)
  have Lnn : ∀ j, 0 ≤ (2*P.M+(1+P.δ)*P.T)^2*B.floorCost j := fun j => mul_nonneg (sq_nonneg _) (fl j).le
  have objOK : ∀ j, claudeOK E (obj j) := by
    intro j
    by_cases nj : near j
    · simp only [obj, ite_eq_left nj]
      exact claude_near_ok _ _ _ _ _ _ _ _ _ _ _ (geo.units_in j) hg p0pos (Lnn j) hν yn
    · simp only [obj, ite_eq_right nj]
      exact claude_far_ok _ _ _ _ _ _ _ _ _ _
  have objNN : ∀ j, claudeNonneg (obj j) := by
    intro j
    by_cases nj : near j
    · simp only [obj, ite_eq_left nj]
      exact claude_near_nonneg _ _ _ _ _ _ _ _ _ _ _ (geo.units_in j) hg p0pos (Lnn j) hν yn
        (fun _ _ => sq_nonneg _)
    · simp only [obj, ite_eq_right nj]
      refine claude_far_nonneg _ _ _ _ _ _ _ _ _ _ hg p0pos yn (fun _ _ => sq_nonneg _) ?_
      intro e
      cases e <;> simp only [supplierPrice] <;> positivity
  have penOK := claude_penalty_ok B.facilities B.reps B.unit B.owner y P.γ (1/(Δ:ℚ)) hg
  have Ωpos : 0 < ∑ j ∈ C, B.floorCost j := by
    obtain ⟨a, ha⟩ := cn
    exact (fl a).trans_le (Finset.single_le_sum (fun i _ => (fl i).le) ha)
  have cpen0 : 0 ≤ (if C0 = 0 then 0 else 4/(P.γ*C0)) := by
    split
    · exact le_refl _
    · have : 0 ≤ C0 := Finset.sum_nonneg fun s hs =>
        (construct_with_geometry C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ P.γ
          (fun i hi => (opened i hi).1) one fpos.le diag sym nn tri dpos (by linarith [P.delta.2]) pm).2.2.2.2.2.1
          s hs |>.2.2.1
      have := P.boost.1
      positivity
  let J := claudeAdd (claudeScale (1/∑ j ∈ C, B.floorCost j) (claudeSum (C.sort (· ≤ ·)) obj))
    (claudeScale (if C0 = 0 then 0 else 4/(P.γ*C0)) pen)
  have JOK : claudeOK E J := claude_ok_add _ _ _
    (claude_ok_scale _ _ (by positivity) _ (claude_ok_sum _ _ _ (fun j _ => objOK j)))
    (claude_ok_scale _ _ cpen0 _ penOK)
  let n := rawTable B q J
  obtain ⟨valid, cost, raw⟩ := explicit_raw_costs d C G k Δ dp W h hp P separated hard diag sym nn tri J JOK.1 JOK.2
  have chargeJ : ∀ x, J.charge x = 1/(∑ j ∈ C, B.floorCost j) * (∑ j ∈ C, (obj j).charge x) +
      (if C0 = 0 then 0 else 4/(P.γ*C0)) * pen.charge x := by
    intro x
    simp only [J, claude_charge_add, claude_charge_scale, claude_charge_sum, sorted_sum]
  have noiseJ : ∀ x, J.noise x = 1/(∑ j ∈ C, B.floorCost j) * (∑ j ∈ C, (obj j).noise x) +
      (if C0 = 0 then 0 else 4/(P.γ*C0)) * pen.noise x := by
    intro x
    simp only [J, claude_noise_add, claude_noise_scale, claude_noise_sum, sorted_sum]
  have each : ∀ j ∈ C, (obj j).charge (fun _ => q) + (obj j).noise q ≤ (1+h/4)*B.floorCost j := by
    intro j hj
    by_cases nj : near j
    · simp only [obj, ite_eq_left nj]
      exact near_lp_estimate d C G k Δ dp W h hp P separated hard diag sym nn tri j hj
    · simp only [obj, ite_eq_right nj]
      obtain ⟨rs, low, rp, far⟩ := farOK j hj nj
      exact claude_far_objective_bound d C G k Δ dp W h hp P separated hard diag sym nn tri j hj (rep j) rs low rp far
  have pb := penalty_start B.facilities B.reps B.unit B.owner y Δ dp h hp.le P (fun t _ => geo.units_in t)
    (fun i _ => geo.maps i)
  dsimp only at pb
  have sumb : (∑ j ∈ C, (obj j).charge (fun _ => q)) + (∑ j ∈ C, (obj j).noise q) ≤
      (1+h/4) * ∑ j ∈ C, B.floorCost j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum each
  have start : J.charge (fun _ => q) + J.noise q ≤ 1 + h/2 := by
    rw [chargeJ, noiseJ]
    have hq : 1/(∑ j ∈ C, B.floorCost j) * ((∑ j ∈ C, (obj j).charge (fun _ => q)) + (∑ j ∈ C, (obj j).noise q))
        ≤ 1 + h/4 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ Ωpos]
      exact sumb
    have e : (if C0 = 0 then 0 else 4/(P.γ*C0)) * pen.charge (fun _ => q) +
        (if C0 = 0 then 0 else 4/(P.γ*C0)) * pen.noise q =
        (if C0 = 0 then 0 else 4/(P.γ*C0)) * (pen.charge (fun _ => q) + pen.noise q) := by ring
    nlinarith [hq, pb, e]
  have real : J.charge (fun m i => (n.observe D m i:ℚ)) ≤ J.charge (fun _ => q) + J.noise q := cost
  rw [chargeJ] at real
  have obs : ∀ m i, (0:ℚ) ≤ (n.observe D m i:ℚ) := fun _ _ => Nat.cast_nonneg _
  have Snn : 0 ≤ ∑ j ∈ C, (obj j).charge (fun m i => (n.observe D m i:ℚ)) :=
    Finset.sum_nonneg (fun j _ => claude_charge_nonneg _ (objNN j) _ obs)
  have Pnn : 0 ≤ pen.charge (fun m i => (n.observe D m i:ℚ)) :=
    claude_charge_nonneg _ (claude_penalty_nonneg _ _ _ _ _ _ _) _ obs
  have cP := mul_nonneg cpen0 Pnn
  refine ⟨valid, ?_, ?_, raw⟩
  · have hS : 1/(∑ j ∈ C, B.floorCost j) * (∑ j ∈ C, (obj j).charge (fun m i => (n.observe D m i:ℚ))) ≤ 1 + h/2 := by
      linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ Ωpos] at hS
    exact hS
  · intro c0
    have cpos : 0 < C0 := lt_of_le_of_ne (Finset.sum_nonneg fun s hs =>
        (construct_with_geometry C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ P.γ
          (fun i hi => (opened i hi).1) one fpos.le diag sym nn tri dpos (by linarith [P.delta.2]) pm).2.2.2.2.2.1
          s hs |>.2.2.1) (Ne.symm c0)
    have gpos : 0 < P.γ := P.boost.1
    rw [ite_eq_right c0] at real
    have hS : 0 ≤ 1/(∑ j ∈ C, B.floorCost j) * (∑ j ∈ C, (obj j).charge (fun m i => (n.observe D m i:ℚ))) := by
      positivity
    have key : 4/(P.γ*C0) * pen.charge (fun m i => (n.observe D m i:ℚ)) < 2 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos gpos cpos)] at key
    change pen.charge (fun m i => (n.observe D m i : ℚ)) < P.γ * C0 / 2
    linarith
#print axioms stageATable_spec
end KMeansLP
