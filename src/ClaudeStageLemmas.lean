import LPRawCosts
import FarPrices
import ClientObjectives
import PenaltyCosts
import PreparedFromActivations
import CountStatistics
import OpenNearLpEstimate
import OpenFarLpEstimate

/-! Stage A and Stage B lemmas toward the open goal `restricted_grid_exists`
(Claude, 5 December 2026). See `README.md` in this folder for what is and is not proved. -/
namespace KMeansLP
open KMeansHistory KMeansLinkedGrid KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces KMeansClipHandoff
open scoped BigOperators
noncomputable section

section Combinators
variable {ι κ : Type*}

def claudeAdd (J₁ J₂ : RawObjective ι κ) : RawObjective ι κ :=
  ⟨J₁.fixed+J₂.fixed, J₁.linear++J₂.linear, J₁.squares++J₂.squares⟩

def claudeScale (c : ℚ) (J : RawObjective ι κ) : RawObjective ι κ :=
  ⟨c*J.fixed, J.linear.map (fun t => ⟨t.mark,(t.item.1,c*t.item.2)⟩),
    J.squares.map (fun t => ⟨t.mark,t.support,t.g,t.center,c*t.weight⟩)⟩

def claudeZero : RawObjective ι κ := ⟨0,[],[]⟩

def claudeSum {α : Type*} (l : List α) (f : α → RawObjective ι κ) : RawObjective ι κ :=
  l.foldr (fun a J => claudeAdd (f a) J) claudeZero

/-- The side conditions of `lp_raw_costs` for one objective. -/
def claudeOK (E : Finset ι) (J : RawObjective ι κ) : Prop :=
  (∀ t ∈ J.linear, t.item.1 ∈ E) ∧ (∀ t ∈ J.squares, t.support ⊆ E ∧ 0 ≤ t.g ∧ 0 ≤ t.weight)

/-- Sign conditions giving a nonnegative charge at every nonnegative point. -/
def claudeNonneg (J : RawObjective ι κ) : Prop :=
  0 ≤ J.fixed ∧ (∀ t ∈ J.linear, 0 ≤ t.item.2) ∧ (∀ t ∈ J.squares, 0 ≤ t.weight)

theorem claude_charge_add (J₁ J₂ : RawObjective ι κ) (x : Option κ → Point ι) :
    (claudeAdd J₁ J₂).charge x = J₁.charge x + J₂.charge x := by
  simp only [RawObjective.charge, claudeAdd, List.map_append, List.sum_append]
  ring

theorem claude_noise_add (J₁ J₂ : RawObjective ι κ) (q : Point ι) :
    (claudeAdd J₁ J₂).noise q = J₁.noise q + J₂.noise q := by
  simp only [RawObjective.noise, claudeAdd, List.map_append, List.sum_append]

theorem claude_charge_scale (c : ℚ) (J : RawObjective ι κ) (x : Option κ → Point ι) :
    (claudeScale c J).charge x = c * J.charge x := by
  simp only [RawObjective.charge, claudeScale, List.map_map, Function.comp_def]
  rw [show (fun t : Marked κ (ι × ℚ) => c * t.item.2 * x t.mark t.item.1) =
      (fun t => c * (t.item.2 * x t.mark t.item.1)) from funext fun t => by ring,
    show (fun t : MassTerm ι κ => c * t.weight * (t.g * ∑ i ∈ t.support, x t.mark i - t.center) ^ 2) =
      (fun t => c * (t.weight * (t.g * ∑ i ∈ t.support, x t.mark i - t.center) ^ 2)) from funext fun t => by ring,
    List.sum_map_mul_left, List.sum_map_mul_left]
  ring

theorem claude_noise_scale (c : ℚ) (J : RawObjective ι κ) (q : Point ι) :
    (claudeScale c J).noise q = c * J.noise q := by
  simp only [RawObjective.noise, claudeScale, List.map_map, Function.comp_def]
  rw [show (fun t : MassTerm ι κ => c * t.weight * (t.g ^ 2 * ∑ i ∈ t.support, q i)) =
      (fun t => c * (t.weight * (t.g ^ 2 * ∑ i ∈ t.support, q i))) from funext fun t => by ring,
    List.sum_map_mul_left]

theorem claude_charge_sum {α : Type*} (l : List α) (f : α → RawObjective ι κ) (x : Option κ → Point ι) :
    (claudeSum l f).charge x = (l.map fun a => (f a).charge x).sum := by
  induction l with
  | nil => simp [claudeSum, claudeZero, RawObjective.charge]
  | cons a l ih =>
    simp only [claudeSum, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [claude_charge_add, ih]

theorem claude_noise_sum {α : Type*} (l : List α) (f : α → RawObjective ι κ) (q : Point ι) :
    (claudeSum l f).noise q = (l.map fun a => (f a).noise q).sum := by
  induction l with
  | nil => simp [claudeSum, claudeZero, RawObjective.noise]
  | cons a l ih =>
    simp only [claudeSum, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [claude_noise_add, ih]

theorem claude_ok_add (E : Finset ι) (J₁ J₂ : RawObjective ι κ) (h₁ : claudeOK E J₁) (h₂ : claudeOK E J₂) :
    claudeOK E (claudeAdd J₁ J₂) := by
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact h₁.1 t h
    · exact h₂.1 t h
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact h₁.2 t h
    · exact h₂.2 t h

theorem claude_ok_scale (E : Finset ι) (c : ℚ) (hc : 0 ≤ c) (J : RawObjective ι κ) (h : claudeOK E J) :
    claudeOK E (claudeScale c J) := by
  constructor
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact h.1 u hu
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨s, g, w⟩ := h.2 u hu
    exact ⟨s, g, mul_nonneg hc w⟩

theorem claude_ok_sum {α : Type*} (E : Finset ι) (l : List α) (f : α → RawObjective ι κ)
    (h : ∀ a ∈ l, claudeOK E (f a)) : claudeOK E (claudeSum l f) := by
  induction l with
  | nil => exact ⟨fun t ht => by simp [claudeSum, claudeZero] at ht, fun t ht => by simp [claudeSum, claudeZero] at ht⟩
  | cons a l ih =>
    exact claude_ok_add E _ _ (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem claude_charge_nonneg (J : RawObjective ι κ) (hJ : claudeNonneg J) (x : Option κ → Point ι)
    (hx : ∀ m i, 0 ≤ x m i) : 0 ≤ J.charge x := by
  obtain ⟨f, l, s⟩ := hJ
  unfold RawObjective.charge
  have a : 0 ≤ (J.linear.map (fun t => t.item.2*x t.mark t.item.1)).sum :=
    List.sum_nonneg (fun v hv => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      exact mul_nonneg (l t ht) (hx _ _))
  have b : 0 ≤ (J.squares.map (fun t => t.weight*(t.g*(∑ i ∈ t.support,x t.mark i)-t.center)^2)).sum :=
    List.sum_nonneg (fun v hv => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      exact mul_nonneg (s t ht) (sq_nonneg _))
  linarith
end Combinators

section Objectives
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

theorem claude_direct_mem (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (i : ι)
    (hi : i ∈ F) (hn : owner i = none) : Id.direct i ∈ coordinates F S owner := by
  unfold coordinates
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩, rfl⟩

omit [LinearOrder ι] in
theorem claude_overlap_nonneg (A F : Finset ι) (owner : ι → Option κ) (y : ι → ℚ) (sub : A ⊆ F)
    (yn : ∀ i ∈ F, 0 ≤ y i) (s : κ) : 0 ≤ overlap A F owner y s :=
  div_nonneg (Finset.sum_nonneg fun i hi => yn i (sub (Finset.mem_filter.mp hi).1))
    (Finset.sum_nonneg fun i hi => yn i (Finset.mem_filter.mp hi).1)

theorem claude_near_ok (A F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y price : ι → ℚ) (g p0 L ν : ℚ) (sub : A ⊆ F) (hg : 0 ≤ g) (hp : 0 < p0) (hL : 0 ≤ L) (hν : 0 < ν)
    (yn : ∀ i ∈ F, 0 ≤ y i) :
    claudeOK (coordinates F S owner) (nearObjective A F S units owner y price g p0 L ν) := by
  have dm (i : ι) (hi : i ∈ pieces A owner none) : Id.direct i ∈ coordinates F S owner :=
    claude_direct_mem F S owner i (sub (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2
  constructor
  · intro t ht
    simp only [nearObjective, List.mem_map, Finset.mem_sort] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    exact dm i hi
  · intro t ht
    simp only [nearObjective, List.mem_cons, List.mem_map, Finset.mem_sort] at ht
    rcases ht with rfl | ⟨u, hu, rfl⟩
    · refine ⟨?_, hg, by positivity⟩
      intro e he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
      exact dm i hi
    · refine ⟨Finset.filter_subset _ _, hg, ?_⟩
      have w := claude_overlap_nonneg A F owner y sub yn u
      have k : 0 ≤ 1/p0 := by positivity
      positivity

theorem claude_near_nonneg (A F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y price : ι → ℚ) (g p0 L ν : ℚ) (sub : A ⊆ F) (hg : 0 ≤ g) (hp : 0 < p0) (hL : 0 ≤ L) (hν : 0 < ν)
    (yn : ∀ i ∈ F, 0 ≤ y i) (pn : ∀ i ∈ A, 0 ≤ price i) :
    claudeNonneg (nearObjective A F S units owner y price g p0 L ν) := by
  have k : 0 ≤ 1/p0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [nearObjective]
    have s : 0 ≤ ∑ i ∈ A \ pieces A owner none, y i * price i := Finset.sum_nonneg fun i hi =>
      mul_nonneg (yn i (sub (Finset.mem_sdiff.mp hi).1)) (pn i (Finset.mem_sdiff.mp hi).1)
    positivity
  · intro t ht
    simp only [nearObjective, List.mem_map, Finset.mem_sort] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    exact mul_nonneg hg (pn i (Finset.mem_filter.mp hi).1)
  · intro t ht
    simp only [nearObjective, List.mem_cons, List.mem_map, Finset.mem_sort] at ht
    rcases ht with rfl | ⟨u, hu, rfl⟩
    · positivity
    · have w := claude_overlap_nonneg A F owner y sub yn u
      positivity

theorem claude_far_ok (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y price : ι → ℚ) (supplier : Id ι κ → ℚ) (s : κ) (g p0 : ℚ) :
    claudeOK (coordinates F S owner) (farObjective F S units owner y price supplier s g p0) := by
  constructor
  · intro t ht
    simp only [farObjective, List.mem_map, Finset.mem_sort] at ht
    obtain ⟨e, he, rfl⟩ := ht
    exact (Finset.mem_filter.mp he).1
  · intro t ht
    simp [farObjective] at ht

theorem claude_far_nonneg (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y price : ι → ℚ) (supplier : Id ι κ → ℚ) (s : κ) (g p0 : ℚ) (hg : 0 ≤ g) (hp : 0 < p0)
    (yn : ∀ i ∈ F, 0 ≤ y i) (pn : ∀ i ∈ F, 0 ≤ price i) (sn : ∀ e, 0 ≤ supplier e) :
    claudeNonneg (farObjective F S units owner y price supplier s g p0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [farObjective]
    have a : 0 ≤ ∑ i ∈ pieces F owner (some s), y i * price i := Finset.sum_nonneg fun i hi =>
      mul_nonneg (yn i (Finset.mem_filter.mp hi).1) (pn i (Finset.mem_filter.mp hi).1)
    have k : 0 ≤ 1/p0 := by positivity
    positivity
  · intro t ht
    simp only [farObjective, List.mem_map, Finset.mem_sort] at ht
    obtain ⟨e, _, rfl⟩ := ht
    exact mul_nonneg hg (sn e)
  · intro t ht
    simp [farObjective] at ht

theorem claude_penalty_ok (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y : ι → ℚ) (γ g : ℚ) (hg : 0 ≤ g) :
    claudeOK (coordinates F S owner) (penaltyObjective F S units owner y γ g) := by
  constructor
  · intro t ht
    simp [penaltyObjective] at ht
  · intro t ht
    simp only [penaltyObjective, List.mem_map, Finset.mem_sort] at ht
    obtain ⟨u, _, rfl⟩ := ht
    exact ⟨Finset.filter_subset _ _, hg, by norm_num⟩

theorem claude_penalty_nonneg (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y : ι → ℚ) (γ g : ℚ) : claudeNonneg (penaltyObjective F S units owner y γ g) := by
  refine ⟨le_refl _, ?_, ?_⟩
  · intro t ht
    simp [penaltyObjective] at ht
  · intro t ht
    simp only [penaltyObjective, List.mem_map, Finset.mem_sort] at ht
    obtain ⟨u, _, rfl⟩ := ht
    norm_num
end Objectives

local instance claudeLabelOrder {X : Type*} [LinearOrder X] : LinearOrder (KMeansNearestPieces.Label X) := labelOrder

/-- At the LP start point the far-client objective handed to `lp_raw_costs`
(`farObjective`, with the supplier prices of GP.25) has exactly the value `farEstimate`. -/
theorem claude_far_objective_start {X : Type*} [LinearOrder X] (B : Setup X) (d : X → X → ℚ)
    (j s : X) (γ p0 : ℚ) (Δ : ℕ) (dp : 0<Δ) :
    let y := fun p : KMeansNearestPieces.Label X => heft p.2
    let price := fun p : KMeansNearestPieces.Label X => (d j p.1)^2
    let sup := supplierPrice price (fun t => (unitRadius (B.bundle t) d j)^2) (nearestOther B.reps d)
    let q := fun e => (Δ:ℚ)*wt B.unit B.owner y γ e
    let J := farObjective B.facilities B.reps B.unit B.owner y price sup s (1/(Δ:ℚ)) p0
    J.charge (fun _ => q)+J.noise q=farEstimate B d y j s γ p0 := by
  intro y price sup q J
  have dq : (Δ:ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  rw [far_value, far_noise, add_zero]
  unfold farEstimate
  dsimp only
  have term : ∀ e, 1/(Δ:ℚ)*sup e*q e = wt B.unit B.owner y γ e*sup e := by
    intro e
    simp only [q]
    field_simp
  simp only [term]
  convert rfl using 6

/-- The far-client bound of `far_lp_estimate`, restated for the objective consumed by
`lp_raw_costs`. -/
theorem claude_far_objective_bound {X : Type*} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ)
    (dp : 0<Δ) (W : Assignment (fun (j:C) (i:G) => d j i) k) (h : ℚ) (hp : 0<h) (P : Parameters Δ h)
    (separated : ∀ i j,d i j=0 → i=j) (hard : ¬(C ⊆ G ∧ C.card≤k))
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j) (tri : ∀ i j k,d i j≤d i k+d j k) :
    let B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ
    let y := fun p : KMeansNearestPieces.Label X => heft p.2
    let q := fun e => (Δ:ℚ)*wt B.unit B.owner y P.γ e
    ∀ j ∈ C,∀ s ∈ B.reps,B.floorCost s≤B.floorCost j → (d s j)^2≤4*P.M^2*B.floorCost j →
      P.T^2*B.floorCost j<(farScale B d y s)^2 →
      let price := fun p : KMeansNearestPieces.Label X => (d j p.1)^2
      let sup := supplierPrice price (fun t => (unitRadius (B.bundle t) d j)^2) (nearestOther B.reps d)
      let J := farObjective B.facilities B.reps B.unit B.owner y price sup s (1/(Δ:ℚ)) (1-1/(P.δ*P.M))
      J.charge (fun _ => q)+J.noise q≤(1+h/4)*B.floorCost j := by
  intro B y q j hj s hs low rep far price sup J
  rw [claude_far_objective_start B d j s P.γ (1-1/(P.δ*P.M)) Δ dp]
  exact far_lp_estimate d C G k Δ W h hp P separated hard diag sym nn tri j hj s hs low rep far

section StageA
local instance (priority := high) claudeLabelDecEq {X : Type*} [LinearOrder X] :
    DecidableEq (KMeansNearestPieces.Label X) := (labelOrder (X:=X)).toDecidableEq

/-- Stage A (GP.14–GP.17 and GP.31) on a hard restriction: one integral star table
for the near-client, far-client and penalty objectives at once. -/
theorem claude_stage_a {X : Type} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ) (dp : 0<Δ)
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
    ∃ n : Counts (Id (KMeansNearestPieces.Label X) X) X, n.valid E D q ∧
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
    · simp only [obj, if_pos nj]
      exact claude_near_ok _ _ _ _ _ _ _ _ _ _ _ (geo.units_in j) hg p0pos (Lnn j) hν yn
    · simp only [obj, if_neg nj]
      exact claude_far_ok _ _ _ _ _ _ _ _ _ _
  have objNN : ∀ j, claudeNonneg (obj j) := by
    intro j
    by_cases nj : near j
    · simp only [obj, if_pos nj]
      exact claude_near_nonneg _ _ _ _ _ _ _ _ _ _ _ (geo.units_in j) hg p0pos (Lnn j) hν yn
        (fun _ _ => sq_nonneg _)
    · simp only [obj, if_neg nj]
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
  obtain ⟨n, valid, cost, raw⟩ := lp_raw_costs d C G k Δ dp W h hp P separated hard diag sym nn tri J JOK.1 JOK.2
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
    · simp only [obj, if_pos nj]
      exact near_lp_estimate d C G k Δ dp W h hp P separated hard diag sym nn tri j hj
    · simp only [obj, if_neg nj]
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
  refine ⟨n, valid, ?_, ?_, raw⟩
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
    rw [if_neg c0] at real
    have hS : 0 ≤ 1/(∑ j ∈ C, B.floorCost j) * (∑ j ∈ C, (obj j).charge (fun m i => (n.observe D m i:ℚ))) := by
      positivity
    have key : 4/(P.γ*C0) * pen.charge (fun m i => (n.observe D m i:ℚ)) < 2 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos gpos cpos)] at key
    linarith
end StageA


open KMeansGridEstimator KMeansStageB KMeansGridHandoff

section StageB
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

/-- Port helper (Lean 4.34.1): unfolding `directLabel` with `simp` now leaves an embedding
literal whose `inj'` field is not type-correct at implicit transparency, so `coeFn_mk` no
longer fires; rewrite the application directly instead. -/
private theorem claude_directLabel_apply (x : ι) : (directLabel x : Id ι κ) = Id.direct x := rfl

/-- Activations of one target, read through `observe`, add up to its incoming count. -/
theorem claude_target_sum (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (n : Counts (Id ι κ) κ) (q : Point (Id ι κ))
    (valid : n.valid (coordinates F S owner) (targets S units owner) q) (t : κ) :
    (∑ e ∈ targetSet (coordinates F S owner) (targets S units owner) t,
      (n.observe (targets S units owner) (some t) e : ℚ)) =
      (incomingCount (coordinates F S owner) n.activation t : ℚ) := by
  unfold targetSet incomingCount
  rw [Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e he
  by_cases ht : t ∈ targets S units owner e
  · simp [Counts.observe, ht]
  · simp [ht, ((valid e he).2.2 t).2 ht]

omit [LinearOrder ι] in
/-- The handoff coordinates are nonnegative. -/
theorem claude_handoff_nonneg (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (y : Point ι) (Δ : ℕ)
    (o : ι → ℕ) (a : κ → ℕ) (yn : ∀ i ∈ F, 0 ≤ y i) (mpos : ∀ s ∈ S, 0 < mass F owner y s)
    (maps : ∀ i ∈ F, owner i ∈ S.insertNone) (i : ι) (hi : i ∈ F) : 0 ≤ handoff F owner y Δ o a i := by
  unfold handoff
  split
  · positivity
  · rename_i s e
    have hs : s ∈ S := Finset.some_mem_insertNone.mp (e ▸ maps i hi)
    have := mpos s hs
    have := yn i hi
    positivity

omit [LinearOrder ι] in
/-- On the bundle pieces of a client unit the rescaled handoff mass is the overlap weight
times the clipped bundle fraction (GP.19). -/
theorem claude_bundle_offer (A F : Finset ι) (owner : ι → Option κ) (y : Point ι) (Δ : ℕ)
    (dp : 0 < Δ) (even : Even Δ) (o : ι → ℕ) (a : κ → ℕ) (s : κ) (hm : 0 < mass F owner y s) :
    (∑ i ∈ pieces A owner (some s), 1/(Δ:ℚ) * handoff F owner y Δ o a i) =
      overlap A F owner y s * (1 - min ((a s:ℚ)/Δ) (1/2)) := by
  have dq : (Δ:ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  have fit : clipped Δ (a s) ≤ Δ := (min_le_right _ _).trans (Nat.div_le_self _ _)
  have cm := clipped_mass Δ (a s) dp even
  have each : ∀ i ∈ pieces A owner (some s), 1/(Δ:ℚ) * handoff F owner y Δ o a i =
      (1 - min ((a s:ℚ)/Δ) (1/2)) / mass F owner y s * y i := by
    intro i hi
    simp only [handoff, (Finset.mem_filter.mp hi).2]
    rw [Nat.cast_sub fit, ← cm]
    field_simp
  rw [Finset.sum_congr rfl each, ← Finset.mul_sum]
  unfold overlap pieceMass
  change _ * (∑ i ∈ pieces A owner (some s), y i) = (∑ i ∈ pieces A owner (some s), y i) / mass F owner y s * _
  ring

/-- A near-client Stage B plan (GP.27-GP.29): it is supplied by the handoff of the realized
Stage A table and its starting cost is at most the client's Stage A objective at that table. -/
theorem claude_near_plan {R : Type*} [DecidableEq R]
    (A F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ) (y price : ι → ℚ)
    (γ p0 L ν : ℚ) (Δ : ℕ) (dp : 0 < Δ) (even : Even Δ) (n : Counts (Id ι κ) κ) (H : Finset ι)
    (sub : A ⊆ F) (maps : ∀ i ∈ F, owner i ∈ S.insertNone) (yn : ∀ i ∈ F, 0 ≤ y i)
    (low : ∀ s ∈ S, p0 ≤ mass F owner y s) (hp0 : 0 < p0) (pn : ∀ i ∈ F, 0 ≤ price i)
    (valid : n.valid (coordinates F S owner) (targets S units owner) (fun e => (Δ:ℚ)*wt units owner y γ e))
    (wn : ∀ s ∈ S, 0 ≤ overlap A F owner y s) (wsum : ∑ s ∈ S, overlap A F owner y s ≤ 1/p0)
    (small : ∀ s ∈ S, deficit units owner y s ≤ 1/2)
    (unitA : pieceMass A owner y none + ∑ s ∈ S, overlap A F owner y s * (1 - deficit units owner y s) = 1)
    (hH : H ⊆ F) (wholeH : whole (blocks F S owner) H)
    (backup : 1 ≤ 1/(Δ:ℚ) * ∑ i ∈ H, handoff F owner y Δ (fun i => n.opening (Id.direct i))
      (incomingCount (coordinates F S owner) n.activation) i)
    (cheap : ∀ i ∈ H, price i ≤ L) (hL : 0 ≤ L) (hν : 0 < ν) :
    let q := handoff F owner y Δ (fun i => n.opening (Id.direct i)) (incomingCount (coordinates F S owner) n.activation)
    let T := A.filter (fun i => owner i ≠ none)
    let v := fun i => if i ∈ A ∧ owner i = none then (1/(Δ:ℚ)) * (n.nominal (Id.direct i) : ℚ) else 0
    let p : Plan ι R := Plan.near H T v L ν
    weightsValid p ∧ supplied F (blocks F S owner) (1/(Δ:ℚ)) q price p ∧
      startClient F (1/(Δ:ℚ)) q price p ≤
        (nearObjective A F S units owner y price (1/(Δ:ℚ)) p0 L ν).charge
          (fun m i => (n.observe (targets S units owner) m i : ℚ)) := by
  intro q T v p
  have dq : (Δ:ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  have gn : 0 ≤ 1/(Δ:ℚ) := by positivity
  have mpos : ∀ s ∈ S, 0 < mass F owner y s := fun s hs => hp0.trans_le (low s hs)
  have qn : ∀ i ∈ F, 0 ≤ q i := claude_handoff_nonneg F S owner y Δ _ _ yn mpos maps
  have mapsA : ∀ i ∈ A, owner i ∈ S.insertNone := fun i hi => maps i (sub hi)
  have nomle : ∀ i ∈ pieces A owner none, n.nominal (Id.direct i) ≤ n.opening (Id.direct i) := by
    intro i hi
    exact (valid _ (claude_direct_mem F S owner i (sub (Finset.mem_filter.mp hi).1)
      (Finset.mem_filter.mp hi).2)).2.1
  have qdirect : ∀ i, owner i = none → q i = (n.opening (Id.direct i) : ℚ) := by
    intro i hi
    simp only [q, handoff, hi]
  have offer := fun s (hs : s ∈ S) => claude_bundle_offer A F owner y Δ dp even
    (fun i => n.opening (Id.direct i)) (incomingCount (coordinates F S owner) n.activation) s (mpos s hs)
  refine ⟨⟨hL, hν⟩, ⟨hH, wholeH, backup, cheap, ?_⟩, ?_⟩
  · intro i _ _
    simp only [v]
    split_ifs with hv
    · rw [qdirect i hv.2, Nat.floor_natCast]
      refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ gn⟩
      exact_mod_cast nomle i (Finset.mem_filter.mpr hv)
    · exact ⟨le_refl _, by positivity⟩
  have offEq : ∀ f : ι → ℚ, ∑ i ∈ F, f i * offered (1/(Δ:ℚ)) q T v i =
      (∑ i ∈ pieces A owner none, f i * (1/(Δ:ℚ) * (n.nominal (Id.direct i) : ℚ))) +
        ∑ s ∈ S, ∑ i ∈ pieces A owner (some s), f i * (1/(Δ:ℚ) * q i) := by
    intro f
    have out : ∀ i ∈ F, i ∉ A → f i * offered (1/(Δ:ℚ)) q T v i = 0 := by
      intro i _ hiA
      have hT : i ∉ T := fun h => hiA (Finset.mem_filter.mp h).1
      simp [offered, hT, v, hiA]
    rw [← Finset.sum_subset sub out, split A S owner _ mapsA]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hiA, hn⟩ := Finset.mem_filter.mp hi
      have hT : i ∉ T := fun h => (Finset.mem_filter.mp h).2 hn
      simp [offered, hT, v, hiA, hn]
    · apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hiA, hs⟩ := Finset.mem_filter.mp hi
      have hT : i ∈ T := Finset.mem_filter.mpr ⟨hiA, by rw [hs]; exact Option.some_ne_none s⟩
      simp [offered, hT]
  have bundleSum : ∀ s ∈ S, ∑ i ∈ pieces A owner (some s), 1/(Δ:ℚ) * q i =
      overlap A F owner y s * (1 - min ((incomingCount (coordinates F S owner) n.activation s:ℚ)/Δ) (1/2)) :=
    fun s hs => offer s hs
  have sum1 : ∑ i ∈ F, offered (1/(Δ:ℚ)) q T v i =
      1/(Δ:ℚ) * (∑ i ∈ pieces A owner none, (n.nominal (Id.direct i) : ℚ)) +
        ∑ s ∈ S, overlap A F owner y s * (1 - min ((incomingCount (coordinates F S owner) n.activation s:ℚ)/Δ) (1/2)) := by
    have h := offEq (fun _ => 1)
    simp only [one_mul] at h
    rw [h, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl bundleSum
  have minfacts : ∀ s, 0 ≤ min ((incomingCount (coordinates F S owner) n.activation s:ℚ)/Δ) (1/2) :=
    fun s => le_min (by positivity) (by norm_num)
  have varMass : 1/(Δ:ℚ) * ∑ i ∈ F with i ∈ T, q i ≤ 1/p0 := by
    have tsub : T ⊆ F := fun i hi => sub (Finset.mem_filter.mp hi).1
    have e1 : F.filter (· ∈ T) = T := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨tsub h, h⟩⟩
    rw [e1, Finset.mul_sum]
    have e2 : ∑ i ∈ T, 1/(Δ:ℚ) * q i = ∑ s ∈ S, ∑ i ∈ pieces A owner (some s), 1/(Δ:ℚ) * q i := by
      rw [Finset.sum_filter, split A S owner _ mapsA]
      have z : ∑ i ∈ pieces A owner none, (if owner i ≠ none then 1/(Δ:ℚ) * q i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [z, zero_add]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro i hi
      simp [(Finset.mem_filter.mp hi).2]
    rw [e2, Finset.sum_congr rfl bundleSum]
    refine le_trans (Finset.sum_le_sum fun s hs => ?_) wsum
    have := wn s hs
    have := minfacts s
    nlinarith
  have nh := near_handoff (κ := κ) F H T S (1/(Δ:ℚ)) L ν (1/p0) q price v (overlap A F owner y)
    (fun s => (incomingCount (coordinates F S owner) n.activation s:ℚ)/Δ) (deficit units owner y)
    (pieceMass A owner y none) (1/(Δ:ℚ) * ∑ i ∈ pieces A owner none, (n.nominal (Id.direct i):ℚ))
    qn gn hL hν wn wsum small unitA sum1 varMass
  have same : startClient F (1/(Δ:ℚ)) q price p = startClient F (1/(Δ:ℚ)) q price (Plan.near (κ:=κ) H T v L ν) := rfl
  rw [same]
  refine nh.trans ?_
  simp only [nearObjective, RawObjective.charge, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, sorted_sum, List.map_nil, List.sum_nil, add_zero, Finset.sum_map]
  simp only [claude_target_sum F S units owner n _ valid]
  simp only [Counts.observe, claude_directLabel_apply]
  have qle : ∀ s ∈ S, ∀ i ∈ pieces A owner (some s), 1/(Δ:ℚ) * q i ≤ 1/p0 * y i := by
    intro s hs i hi
    have hown := (Finset.mem_filter.mp hi).2
    have hiF := sub (Finset.mem_filter.mp hi).1
    simp only [q, handoff, hown]
    have h1 : ((Δ - clipped Δ (incomingCount (coordinates F S owner) n.activation s) : ℕ) : ℚ) ≤ Δ := by
      exact_mod_cast Nat.sub_le _ _
    have m := mpos s hs
    have l := low s hs
    have yi := yn i hiF
    calc 1/(Δ:ℚ) * (((Δ - clipped Δ (incomingCount (coordinates F S owner) n.activation s) : ℕ) : ℚ) * y i /
          mass F owner y s) ≤ 1/(Δ:ℚ) * ((Δ:ℚ) * y i / mass F owner y s) := by gcongr
      _ = y i / mass F owner y s := by field_simp
      _ ≤ y i / p0 := div_le_div_of_nonneg_left yi hp0 l
      _ = 1/p0 * y i := by ring
  have S1eq : ∑ i ∈ A \ pieces A owner none, y i * price i =
      ∑ s ∈ S, ∑ i ∈ pieces A owner (some s), y i * price i := by
    have h1 := Finset.sum_sdiff (Finset.filter_subset (fun i => owner i = none) A) (f := fun i => y i * price i)
    have h2 := split A S owner (fun i => y i * price i) mapsA
    simp only [pieces] at h1 h2 ⊢
    linarith
  have lin1 : ∑ s ∈ S, ∑ i ∈ pieces A owner (some s), price i * (1/(Δ:ℚ) * q i) ≤
      1/p0 * ∑ i ∈ A \ pieces A owner none, y i * price i := by
    rw [S1eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := qle s hs i hi
    have pi := pn i (sub (Finset.mem_filter.mp hi).1)
    nlinarith
  have dl : ∑ i ∈ pieces A owner none, price i * (1/(Δ:ℚ) * (n.nominal (Id.direct i) : ℚ)) =
      ∑ x ∈ pieces A owner none, 1/(Δ:ℚ) * price x * (n.nominal (Id.direct x) : ℚ) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  have tsq : ∑ x ∈ S, L * (2 * (1/p0) * overlap A F owner y x) / (4 * ν) *
      (1/(Δ:ℚ) * (incomingCount (coordinates F S owner) n.activation x : ℚ) - deficit units owner y x) ^ 2 =
      L * 2 * (1/p0) / (4 * ν) * ∑ x ∈ S, overlap A F owner y x *
        ((incomingCount (coordinates F S owner) n.activation x : ℚ) / Δ - deficit units owner y x) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [one_div_mul_eq_div]
    ring
  rw [offEq price, tsq]
  have br : L * ((2 * (pieceMass A owner y none - 1/(Δ:ℚ) * ∑ i ∈ pieces A owner none, (n.nominal (Id.direct i) : ℚ)) ^ 2 +
      2 * (1/p0) * ∑ x ∈ S, overlap A F owner y x *
        ((incomingCount (coordinates F S owner) n.activation x : ℚ) / Δ - deficit units owner y x) ^ 2 +
      1/(Δ:ℚ) * (1/p0)) / (4 * ν) + ν) =
      L * (1/(Δ:ℚ) * (1/p0) / (4 * ν) + ν) +
      (L * 2 / (4 * ν) * (1/(Δ:ℚ) * ∑ x ∈ pieces A owner none, (n.nominal (Id.direct x) : ℚ) -
        pieceMass A owner y none) ^ 2 +
      L * 2 * (1/p0) / (4 * ν) * ∑ x ∈ S, overlap A F owner y x *
        ((incomingCount (coordinates F S owner) n.activation x : ℚ) / Δ - deficit units owner y x) ^ 2) := by
    field_simp
    ring
  rw [br, dl]
  linarith [lin1]
end StageB

section FarPlan
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

theorem claude_far_start {R : Type*} [DecidableEq R] (F : Finset ι) (g : ℚ) (q price : Point ι)
    (G : Finset R) (grp : ι → R) (own : R) (need ceil : R → ℚ) (hown : own ∈ G) :
    startClient F g q price (Plan.far G grp own need ceil) =
      (∑ i ∈ F.filter (fun i => grp i = own), price i * (g * q i)) +
        ∑ k ∈ G, (if k = own then 0 else ceil k * need k) := by
  unfold startClient
  simp only [model, if_pos hown, KMeansChordObjective.actual, KMeansChordObjective.variance, List.map_nil, List.sum_nil, add_zero, eval_affine,
    KMeansBundleClosing.remainder]
  have e : ∑ x ∈ F with grp x = own, price x * (g * q x) =
      (∑ x ∈ F with grp x = own, price x * (g * (⌊q x⌋₊ : ℚ))) +
        ∑ x ∈ F with grp x = own, price x * g * (q x - (⌊q x⌋₊ : ℚ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  linarith [e]

/-- Group of a facility piece in a far-client plan: the bundle of its owner, or the piece. -/
def claudeGroup (owner : ι → Option κ) (i : ι) : κ ⊕ ι :=
  match owner i with
  | some t => Sum.inl t
  | none => Sum.inr i

/-- Group that supplies a star (GP.8): its own piece, or the bundle that supplies it. -/
def claudeStarGroup (nearest : κ → κ) : Id ι κ → κ ⊕ ι
  | .direct i => Sum.inr i
  | .transport _ t => Sum.inl t
  | .extra t => Sum.inl (nearest t)

theorem claude_group_fiber (F : Finset ι) (owner : ι → Option κ) (t : κ) :
    F.filter (fun i => claudeGroup owner i = Sum.inl t) = pieces F owner (some t) := by
  ext i
  simp only [Finset.mem_filter, pieces]
  simp only [claudeGroup]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> cases h : owner i <;> simp_all

theorem claude_group_whole (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (k : κ ⊕ ι) :
    whole (blocks F S owner) (F.filter (fun i => claudeGroup owner i = k)) := by
  intro B hB
  rcases (block_mem F S owner B).mp hB with ⟨t, _, rfl⟩ | ⟨i, hi, rfl⟩
  · by_cases hk : k = Sum.inl t
    · left
      intro x hx
      obtain ⟨hxF, hxo⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxF, by simp [claudeGroup, hxo, hk]⟩
    · right
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨_, hxo⟩ := Finset.mem_filter.mp hx
      have h := (Finset.mem_filter.mp hx').2
      simp only [claudeGroup, hxo] at h
      exact hk h.symm
  · obtain ⟨hiF, hio⟩ := Finset.mem_filter.mp hi
    by_cases hk : k = Sum.inr i
    · left
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_filter.mpr ⟨hiF, by simp [claudeGroup, hio, hk]⟩
    · right
      rw [Finset.disjoint_singleton_left]
      intro h
      have h' := (Finset.mem_filter.mp h).2
      simp only [claudeGroup, hio] at h'
      exact hk h'.symm

/-- A far-client Stage B plan (GP.28-GP.29) for a client whose representative is `s`. -/
theorem claude_far_plan
    (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ) (y price : ι → ℚ)
    (charge : κ → ℚ) (nearest : κ → κ) (γ p0 : ℚ) (Δ : ℕ) (dp : 0 < Δ) (even : Even Δ)
    (n : Counts (Id ι κ) κ) (s : κ) (hs : s ∈ S) (Astar : Id ι κ → ℕ)
    (maps : ∀ i ∈ F, owner i ∈ S.insertNone) (yn : ∀ i ∈ F, 0 ≤ y i)
    (low : ∀ t ∈ S, p0 ≤ mass F owner y t) (hp0 : 0 < p0) (pn : ∀ i ∈ F, 0 ≤ price i)
    (valid : n.valid (coordinates F S owner) (targets S units owner) (fun e => (Δ:ℚ)*wt units owner y γ e))
    (nearS : ∀ t ∈ S, nearest t ∈ S)
    (chargeBound : ∀ t ∈ S, ∀ i ∈ pieces F owner (some t), price i ≤ charge t)
    (chargeNN : ∀ t, 0 ≤ charge t)
    (selfFree : ∀ e ∈ coordinates F S owner, claudeStarGroup nearest e = Sum.inl s → n.activation e s = 0)
    (hA : ∀ e, Astar e ≤ n.activation e s)
    (hsum : ∑ e ∈ coordinates F S owner, Astar e =
      clipped Δ (incomingCount (coordinates F S owner) n.activation s)) :
    let a := incomingCount (coordinates F S owner) n.activation
    let q := handoff F owner y Δ (fun i => n.opening (Id.direct i)) a
    let G := F.image (claudeGroup owner)
    let need := fun k : κ ⊕ ι => if k = Sum.inl s then 1/(Δ:ℚ) * ((Δ - clipped Δ (a s) : ℕ) : ℚ)
      else 1/(Δ:ℚ) * ∑ e ∈ coordinates F S owner with claudeStarGroup nearest e = k, (Astar e : ℚ)
    let ceil : κ ⊕ ι → ℚ := Sum.elim charge price
    let p : Plan ι (κ ⊕ ι) := Plan.far G (claudeGroup owner) (Sum.inl s) need ceil
    weightsValid p ∧ supplied F (blocks F S owner) (1/(Δ:ℚ)) q price p ∧
      startClient F (1/(Δ:ℚ)) q price p ≤
        (farObjective F S units owner y price (supplierPrice price charge nearest) s (1/(Δ:ℚ)) p0).charge
          (fun m i => (n.observe (targets S units owner) m i : ℚ)) := by
  intro a q G need ceil p
  have dq : (Δ:ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  have gn : 0 ≤ 1/(Δ:ℚ) := by positivity
  have mpos : ∀ t ∈ S, 0 < mass F owner y t := fun t ht => hp0.trans_le (low t ht)
  have Pne : ∀ t ∈ S, ∃ i ∈ F, owner i = some t := by
    intro t ht
    by_contra hne
    push_neg at hne
    have z : mass F owner y t = 0 := Finset.sum_eq_zero fun i hi =>
      absurd (Finset.mem_filter.mp hi).2 (hne i (Finset.mem_filter.mp hi).1)
    exact (mpos t ht).ne' z
  have inG : ∀ t ∈ S, (Sum.inl t : κ ⊕ ι) ∈ G := by
    intro t ht
    obtain ⟨i, hi, ho⟩ := Pne t ht
    exact Finset.mem_image.mpr ⟨i, hi, by simp [claudeGroup, ho]⟩
  have own : (Sum.inl s : κ ⊕ ι) ∈ G := inG s hs
  have grpMem : ∀ e ∈ coordinates F S owner, claudeStarGroup nearest e ∈ G := by
    intro e he
    rcases Finset.mem_union.mp he with grp | extra
    · rcases Finset.mem_union.mp grp with direct | pair
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp direct
        obtain ⟨hiF, hio⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_image.mpr ⟨i, hiF, by simp [claudeGroup, hio]; rfl⟩
      · obtain ⟨⟨s', t⟩, hp, rfl⟩ := Finset.mem_map.mp pair
        exact inG t (Finset.mem_product.mp hp).2
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp extra
      exact inG _ (nearS t ht)
  have fibOwn : ∑ e ∈ coordinates F S owner with claudeStarGroup nearest e = Sum.inl s, (Astar e : ℚ) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    obtain ⟨he, hg⟩ := Finset.mem_filter.mp he
    have := hA e
    rw [selfFree e he hg] at this
    exact_mod_cast Nat.le_zero.mp this
  have fit : clipped Δ (a s) ≤ Δ := (min_le_right _ _).trans (Nat.div_le_self _ _)
  have hsum' : ∑ e ∈ coordinates F S owner, (Astar e : ℚ) = (clipped Δ (a s) : ℚ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hsum
  have bt := bundle_total F S owner y Δ (fun i => n.opening (Id.direct i)) a mpos
  refine ⟨trivial, ⟨fun i hi => Finset.mem_image_of_mem _ hi, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k _
    simp only [need]
    split_ifs <;> positivity
  · have dropIf : ∀ k ∈ G, need k = (if k = Sum.inl s then 1/(Δ:ℚ) * ((Δ - clipped Δ (a s) : ℕ) : ℚ) else 0) +
        1/(Δ:ℚ) * ∑ e ∈ coordinates F S owner with claudeStarGroup nearest e = k, (Astar e : ℚ) := by
      intro k _
      simp only [need]
      split_ifs with hk
      · rw [hk, fibOwn]; ring
      · ring
    rw [Finset.sum_congr rfl dropIf, Finset.sum_add_distrib, Finset.sum_ite_eq' G (Sum.inl s), if_pos own,
      ← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to grpMem, hsum', Nat.cast_sub fit]
    field_simp
    ring
  · intro k hk
    refine ⟨claude_group_whole F S owner k, ?_⟩
    obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hk
    cases ho : owner i with
    | some t =>
      have ht : t ∈ S := Finset.some_mem_insertNone.mp (ho ▸ maps i hiF)
      have gi : claudeGroup owner i = Sum.inl t := by simp [claudeGroup, ho]
      rw [gi, claude_group_fiber F owner t, bt t ht]
      simp only [need]
      by_cases hts : t = s
      · subst hts
        rw [if_pos rfl]
      · rw [if_neg (fun h => hts (Sum.inl.inj h))]
        apply mul_le_mul_of_nonneg_left _ gn
        have h1 : ∑ e ∈ coordinates F S owner with claudeStarGroup nearest e = Sum.inl t, (Astar e : ℚ) ≤
            ∑ e ∈ coordinates F S owner, (Astar e : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
        have h2 : clipped Δ (a s) ≤ Δ - clipped Δ (a t) := by
          obtain ⟨m, hm⟩ := even
          have c1 : clipped Δ (a s) ≤ Δ/2 := min_le_right _ _
          have c2 : clipped Δ (a t) ≤ Δ/2 := min_le_right _ _
          omega
        rw [hsum'] at h1
        calc _ ≤ ((clipped Δ (a s) : ℕ) : ℚ) := h1
          _ ≤ _ := by exact_mod_cast h2
    | none =>
      have gi : claudeGroup owner i = Sum.inr i := by simp [claudeGroup, ho]
      rw [gi]
      have fib : F.filter (fun x => claudeGroup owner x = Sum.inr i) = {i} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        simp only [claudeGroup]
        constructor
        · rintro ⟨_, h⟩
          cases hx : owner x <;> simp_all
        · rintro rfl
          exact ⟨hiF, by simp [ho]⟩
      rw [fib, Finset.sum_singleton]
      have qi : q i = (n.opening (Id.direct i) : ℚ) := by simp only [q, handoff, ho]
      simp only [need, if_neg (Sum.inr_ne_inl), qi]
      apply mul_le_mul_of_nonneg_left _ gn
      have sub1 : (coordinates F S owner).filter (fun e => claudeStarGroup nearest e = Sum.inr i) ⊆
          {Id.direct i} := by
        intro e he
        have h := (Finset.mem_filter.mp he).2
        rw [Finset.mem_singleton]
        cases e with
        | direct j =>
          simp only [claudeStarGroup, Sum.inr.injEq] at h
          rw [h]
        | transport _ _ => simp [claudeStarGroup] at h
        | extra _ => simp [claudeStarGroup] at h
      have dmem : Id.direct i ∈ coordinates F S owner := claude_direct_mem F S owner i hiF ho
      calc ∑ e ∈ coordinates F S owner with claudeStarGroup nearest e = Sum.inr i, (Astar e : ℚ)
          ≤ ∑ e ∈ {Id.direct i}, (Astar e : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg sub1 (fun _ _ _ => Nat.cast_nonneg _)
        _ = Astar (Id.direct i) := Finset.sum_singleton _ _
        _ ≤ n.opening (Id.direct i) := by exact_mod_cast (hA _).trans ((valid _ dmem).2.2 s).1
  · intro i hi _
    cases ho : owner i with
    | some t =>
      have ht : t ∈ S := Finset.some_mem_insertNone.mp (ho ▸ maps i hi)
      simp only [claudeGroup, ho, ceil, Sum.elim_inl]
      exact chargeBound t ht i (Finset.mem_filter.mpr ⟨hi, ho⟩)
    | none =>
      simp only [claudeGroup, ho, ceil, Sum.elim_inr]
      exact le_refl _
  · rw [claude_far_start F (1/(Δ:ℚ)) q price G (claudeGroup owner) (Sum.inl s) need ceil own, far_value,
      claude_group_fiber F owner s]
    have dmemF : ∀ i, Id.direct i ∈ coordinates F S owner → i ∈ F := by
      intro i he
      rcases Finset.mem_union.mp he with grp | extra
      · rcases Finset.mem_union.mp grp with direct | pair
        · obtain ⟨j, hj, h⟩ := Finset.mem_map.mp direct
          have hji : j = i := Id.direct.inj h
          subst hji
          exact (Finset.mem_filter.mp hj).1
        · obtain ⟨_, _, h⟩ := Finset.mem_map.mp pair
          cases h
      · obtain ⟨_, _, h⟩ := Finset.mem_map.mp extra
        cases h
    have first : ∑ i ∈ pieces F owner (some s), price i * (1/(Δ:ℚ) * q i) ≤
        1/p0 * ∑ i ∈ pieces F owner (some s), y i * price i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hown := (Finset.mem_filter.mp hi).2
      have hiF := (Finset.mem_filter.mp hi).1
      have h1 : ((Δ - clipped Δ (a s) : ℕ) : ℚ) ≤ Δ := by exact_mod_cast Nat.sub_le _ _
      have m := mpos s hs
      have l := low s hs
      have yi := yn i hiF
      have pi := pn i hiF
      have qle : 1/(Δ:ℚ) * q i ≤ 1/p0 * y i := by
        simp only [q, handoff, hown]
        calc 1/(Δ:ℚ) * (((Δ - clipped Δ (a s) : ℕ) : ℚ) * y i / mass F owner y s)
            ≤ 1/(Δ:ℚ) * ((Δ:ℚ) * y i / mass F owner y s) := by gcongr
          _ = y i / mass F owner y s := by field_simp
          _ ≤ y i / p0 := div_le_div_of_nonneg_left yi hp0 l
          _ = 1/p0 * y i := by ring
      nlinarith
    have regroup : ∑ k ∈ G, (if k = Sum.inl s then 0 else ceil k * need k) =
        ∑ e ∈ coordinates F S owner, 1/(Δ:ℚ) * ceil (claudeStarGroup nearest e) * (Astar e : ℚ) := by
      have step : ∀ k ∈ G, (if k = Sum.inl s then 0 else ceil k * need k) =
          ∑ e ∈ coordinates F S owner with claudeStarGroup nearest e = k,
            1/(Δ:ℚ) * ceil (claudeStarGroup nearest e) * (Astar e : ℚ) := by
        intro k _
        split_ifs with hk
        · symm
          apply Finset.sum_eq_zero
          intro e he
          obtain ⟨he, hg⟩ := Finset.mem_filter.mp he
          rw [hk] at hg
          have h := hA e
          rw [selfFree e he hg] at h
          simp [Nat.le_zero.mp h]
        · simp only [need, if_neg hk, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e he
          rw [(Finset.mem_filter.mp he).2]
          ring
      rw [Finset.sum_congr rfl step, Finset.sum_fiberwise_of_maps_to grpMem]
    have ceilsup : ∀ e, ceil (claudeStarGroup nearest e) = supplierPrice price charge nearest e := by
      intro e
      cases e <;> rfl
    have supnn : ∀ e ∈ coordinates F S owner, 0 ≤ supplierPrice price charge nearest e := by
      intro e he
      cases e with
      | direct i => exact pn i (dmemF i he)
      | transport _ t => exact chargeNN t
      | extra t => exact chargeNN _
    have second : ∑ e ∈ coordinates F S owner, 1/(Δ:ℚ) * ceil (claudeStarGroup nearest e) * (Astar e : ℚ) ≤
        ∑ e ∈ coordinates F S owner, (if s ∈ targets S units owner e then
          1/(Δ:ℚ) * supplierPrice price charge nearest e * (n.observe (targets S units owner) (some s) e : ℚ)
          else 0) := by
      apply Finset.sum_le_sum
      intro e he
      rw [ceilsup]
      by_cases hd : s ∈ targets S units owner e
      · rw [if_pos hd]
        simp only [Counts.observe, if_pos hd]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA e) (mul_nonneg gn (supnn e he))
      · rw [if_neg hd]
        have z := ((valid e he).2.2 s).2 hd
        have h := hA e
        rw [z] at h
        simp [Nat.le_zero.mp h]
    rw [regroup]
    linarith [first, second]
end FarPlan

/-- GP.20: keep whole activations, at most the available ones, with a prescribed total. -/
theorem claude_retain {α : Type*} [DecidableEq α] (E : Finset α) (A : α → ℕ) (m : ℕ)
    (hm : m ≤ ∑ e ∈ E, A e) : ∃ B : α → ℕ, (∀ e, B e ≤ A e) ∧ ∑ e ∈ E, B e = m := by
  induction E using Finset.induction_on generalizing m with
  | empty => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp at hm ⊢; omega⟩
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx] at hm
    by_cases h : m ≤ ∑ e ∈ s, A e
    · obtain ⟨B, hB, hs⟩ := ih m h
      refine ⟨Function.update B x 0, fun e => ?_, ?_⟩
      · by_cases he : e = x
        · subst he
          simp
        · rw [Function.update_of_ne he]
          exact hB e
      · rw [Finset.sum_insert hx, Function.update_self,
          Finset.sum_congr rfl (fun e he => Function.update_of_ne (ne_of_mem_of_not_mem he hx) _ _), hs]
        simp
    · push_neg at h
      refine ⟨Function.update A x (m - ∑ e ∈ s, A e), fun e => ?_, ?_⟩
      · by_cases he : e = x
        · subst he
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne he]
      · rw [Finset.sum_insert hx, Function.update_self,
          Finset.sum_congr rfl (fun e he => Function.update_of_ne (ne_of_mem_of_not_mem he hx) _ _)]
        omega



section Zero
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
/-- A representative with zero deficit receives no activations (all its stars have zero weight). -/
theorem claude_zero_activation (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y : ι → ℚ) (γ : ℚ) (Δ : ℕ) (n : Counts (Id ι κ) κ) (s : κ)
    (valid : n.valid (coordinates F S owner) (targets S units owner) (fun e => (Δ:ℚ)*wt units owner y γ e))
    (yn : ∀ i ∈ units s, 0 ≤ y i) (zero : deficit units owner y s = 0) :
    ∀ e ∈ coordinates F S owner, n.activation e s = 0 := by
  have out : ∀ i ∈ outside units owner s, y i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => yn i (Finset.mem_filter.mp hi).1)).mp zero
  intro e he
  obtain ⟨op0, _, act⟩ := valid e he
  have op : n.opening e ≤ ⌈(Δ:ℚ)*wt units owner y γ e⌉₊ := op0
  have zq : (Δ:ℚ)*wt units owner y γ e = 0 → n.activation e s = 0 := by
    intro hz
    rw [hz] at op
    simp only [Nat.ceil_zero, nonpos_iff_eq_zero] at op
    have := (act s).1
    omega
  by_cases hd : s ∈ targets S units owner e
  · cases e with
    | direct i =>
      apply zq
      have hi : i ∈ outside units owner s := (Finset.mem_filter.mp hd).2
      simp [wt, out i hi]
    | transport s' t =>
      have : s' = s := (Finset.mem_singleton.mp hd).symm
      subst this
      apply zq
      have z : ∑ i ∈ pieces (outside units owner s') owner (some t), y i = 0 :=
        Finset.sum_eq_zero (fun i hi => out i (Finset.mem_filter.mp hi).1)
      simp only [wt]
      rw [z, mul_zero]
    | extra s' =>
      have : s' = s := (Finset.mem_singleton.mp hd).symm
      subst this
      apply zq
      simp [wt, zero]
  · exact (act s).2 hd
end Zero

section SelfFree
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

/-- No retained activation of target `s` is charged to the bundle of `s` itself. -/
theorem claude_self_free (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y : ι → ℚ) (γ : ℚ) (Δ : ℕ) (n : Counts (Id ι κ) κ) (s : κ) (nearest : κ → κ)
    (valid : n.valid (coordinates F S owner) (targets S units owner) (fun e => (Δ:ℚ)*wt units owner y γ e))
    (yn : ∀ i ∈ units s, 0 ≤ y i) (selfNear : nearest s = s → deficit units owner y s = 0) :
    ∀ e ∈ coordinates F S owner, claudeStarGroup nearest e = Sum.inl s → n.activation e s = 0 := by
  intro e he hg
  obtain ⟨op0, _, act⟩ := valid e he
  have op : n.opening e ≤ ⌈(Δ:ℚ)*wt units owner y γ e⌉₊ := op0
  by_cases hd : s ∈ targets S units owner e
  · cases e with
    | direct i => simp [claudeStarGroup] at hg
    | transport s' t =>
      have ht : t = s := Sum.inl.inj hg
      have hs : s' = s := (Finset.mem_singleton.mp hd).symm
      rw [ht, hs] at op act ⊢
      have z : ∑ i ∈ pieces (outside units owner s) owner (some s), y i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact absurd (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hz : (Δ:ℚ)*wt units owner y γ (Id.transport s s) = 0 := by
        simp only [wt]
        rw [z, mul_zero]
      rw [hz] at op
      simp only [Nat.ceil_zero, nonpos_iff_eq_zero] at op
      have := (act s).1
      omega
    | extra t =>
      have hs : t = s := (Finset.mem_singleton.mp hd).symm
      have ht : nearest t = s := Sum.inl.inj hg
      rw [hs] at ht he ⊢
      exact claude_zero_activation F S units owner y γ Δ n s valid yn (selfNear ht) _ he
  · exact (act s).2 hd
end SelfFree


#print axioms claude_stage_a
#print axioms claude_near_plan
#print axioms claude_far_plan
#print axioms claude_retain
#print axioms claude_self_free
end
end KMeansLP
