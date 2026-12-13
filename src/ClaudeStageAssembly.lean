import ClaudeStageLemmas

/-! Concrete assembly of Stage A and Stage B on a hard restriction (Claude, 5 December 2026):
`claude_stage_data` derives every premise of `gridFromActivations` from the LP output. -/

namespace KMeansLP
open KMeansHistory KMeansLinkedGrid KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces KMeansClipHandoff
open KMeansGridEstimator KMeansStageB KMeansGridHandoff KMeansNearestPieces
open scoped BigOperators
noncomputable section
attribute [local instance] claudeLabelOrder

theorem claude_sq_add (a b α β F : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hF : 0 ≤ F)
    (h1 : a^2 ≤ α^2*F) (h2 : b^2 ≤ β^2*F) : (a+b)^2 ≤ (α+β)^2*F := by
  have hab : a*b ≤ α*β*F := by
    have h3 : (a*b)^2 ≤ (α*β*F)^2 := by
      calc (a*b)^2 = a^2*b^2 := by ring
        _ ≤ (α^2*F)*(β^2*F) := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = (α*β*F)^2 := by ring
    exact (pow_le_pow_iff_left₀ (mul_nonneg ha hb) (by positivity) two_ne_zero).mp h3
  nlinarith

theorem claude_nearest_mem {X : Type*} [LinearOrder X] (S : Finset X) (d : X → X → ℚ) (t : X) (ht : t ∈ S) :
    nearestOther S d t ∈ S := by
  dsimp only [nearestOther]
  split
  · rename_i h
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2
  · exact ht

theorem claude_nearest_self {X : Type*} [LinearOrder X] (S : Finset X) (d : X → X → ℚ) (s : X)
    (self : nearestOther S d s = s) : ¬(S.erase s).Nonempty := by
  intro many
  exact (nearest_other S d s many).2.1 self

/-- Facility pieces lie over facilities of the restriction and have size at most one. -/
theorem claude_piece_facts {X : Type*} [LinearOrder X] (C G : Finset X) (d : X → X → ℚ) (y : X → ℚ)
    (floor M δ : ℚ) (hy : ∀ i ∈ G, 0 ≤ y i ∧ y i ≤ 1) (full : 1 ≤ ∑ i ∈ G, y i) :
    ∀ p ∈ (prepare C G d y floor M δ).facilities, p.1 ∈ G ∧ heft p.2 ≤ 1 := by
  intro p hp
  have mem := (table_mem G C y _ p).mp hp
  refine ⟨mem.1, ?_⟩
  have bounds : ∀ j ∈ C, 0 ≤ value G y (fun i => (d j i)^2) p.1 ∧ value G y (fun i => (d j i)^2) p.1 ≤ y p.1 :=
    fun j _ => (allocation G y (fun i => (d j i)^2) (fun i hi => (hy i hi).1) full (fun _ _ => sq_nonneg _)).1 p.1 mem.1
  obtain ⟨_, shape, _, _⟩ := slices_spec C (y p.1) (fun j => value G y (fun i => (d j i)^2) p.1)
    (hy p.1 mem.1).1 bounds
  obtain ⟨lo, _, hi⟩ := shape p.2 mem.2
  unfold heft
  linarith [(hy p.1 mem.1).2]


/-- GP.29: for a near client the representative's bundle (and, when its deficit is positive,
the bundle of its nearest other representative) lies within `(2M+(1+δ)T)²·V`. -/
theorem claude_backup_price {X : Type*} [LinearOrder X] (B : Setup X) (d : X → X → ℚ) (C : Finset X)
    (M T δ V : ℚ) (geo : Geometry C d M B) (y : Label X → ℚ) (j s : X) (hs : s ∈ B.reps)
    (dn : 0 ≤ δ) (Tn : 0 ≤ T) (Mn : 0 ≤ M) (Vn : 0 ≤ V)
    (nn : ∀ i j, 0 ≤ d i j) (sym : ∀ i j, d i j = d j i) (tri : ∀ i j k, d i j ≤ d i k + d j k)
    (chosen : ∀ t, B.bundle t = KMeansConcreteBundles.bundle B.reps d B.unit (fun a i => d a i.1) δ t)
    (owns : ∀ t ∈ B.reps, pieces B.facilities B.owner (some t) = B.bundle t)
    (rep : (d s j)^2 ≤ 4*M^2*V) (nearc : (farScale B d y s)^2 ≤ T^2*V) :
    let t := if deficit B.unit B.owner y s = 0 then s else nearestOther B.reps d s
    ∀ i ∈ B.facilities, (B.owner i = some s ∨ B.owner i = some t) → (d j i.1)^2 ≤ (2*M+(1+δ)*T)^2*V := by
  intro t i hi hown
  have a2 : (d j s)^2 ≤ (2*M)^2*V := by rw [sym j s]; nlinarith
  have mono : (2*M+T)^2*V ≤ (2*M+(1+δ)*T)^2*V := by
    apply mul_le_mul_of_nonneg_right _ Vn
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  by_cases dz : deficit B.unit B.owner y s = 0
  · have ht : t = s := if_pos dz
    have own : B.owner i = some s := by rcases hown with h | h <;> [exact h; exact ht ▸ h]
    have inUnit : i ∈ B.unit s := geo.bundle_in s hs (Finset.mem_filter.mpr ⟨hi, own⟩)
    have fs : farScale B d y s = unitRadius (B.unit s) d s := by unfold farScale; rw [if_pos dz]
    have b1 : d s i.1 ≤ unitRadius (B.unit s) d s := radius_inside _ _ _ _ inUnit
    have b2 : (d s i.1)^2 ≤ T^2*V := by
      calc (d s i.1)^2 ≤ (unitRadius (B.unit s) d s)^2 := pow_le_pow_left₀ (nn _ _) b1 2
        _ = (farScale B d y s)^2 := by rw [fs]
        _ ≤ T^2*V := nearc
    have tri1 : d j i.1 ≤ d j s + d s i.1 := by linarith [tri j i.1 s, sym i.1 s]
    calc (d j i.1)^2 ≤ (d j s + d s i.1)^2 := pow_le_pow_left₀ (nn _ _) tri1 2
      _ ≤ (2*M+T)^2*V := claude_sq_add _ _ _ _ _ (nn _ _) (nn _ _) (by positivity) Tn Vn a2 b2
      _ ≤ _ := mono
  · have ht : t = nearestOther B.reps d s := if_neg dz
    have ne : (outside B.unit B.owner s).Nonempty := by
      by_contra empty
      apply dz
      unfold deficit
      rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.sum_empty]
    obtain ⟨p, hp⟩ := ne
    obtain ⟨many, _⟩ := outside_gap B d δ s p (chosen s) (owns s hs) hp
    obtain ⟨tmem, tne, dst⟩ := nearest_other B.reps d s many
    have fs : farScale B d y s = KMeansConcreteBundles.other B.reps d s := by unfold farScale; rw [if_neg dz]
    have Ln : 0 ≤ KMeansConcreteBundles.other B.reps d s := dst ▸ nn _ _
    have L2 : ((1+δ)*KMeansConcreteBundles.other B.reps d s)^2 ≤ ((1+δ)*T)^2*V := by
      have h := nearc
      rw [fs] at h
      calc ((1+δ)*KMeansConcreteBundles.other B.reps d s)^2 = (1+δ)^2*(KMeansConcreteBundles.other B.reps d s)^2 := by ring
        _ ≤ (1+δ)^2*(T^2*V) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = ((1+δ)*T)^2*V := by ring
    have close : d j i.1 ≤ d j s + (1+δ)*KMeansConcreteBundles.other B.reps d s := by
      rcases hown with own | own
      · have inB : i ∈ B.bundle s := by rw [← owns s hs]; exact Finset.mem_filter.mpr ⟨hi, own⟩
        rw [chosen s, KMeansConcreteBundles.bundle, if_pos many] at inB
        have b := (Finset.mem_filter.mp inB).2
        linarith [tri j i.1 s, sym i.1 s, mul_nonneg dn Ln]
      · rw [ht] at own
        have inB : i ∈ B.bundle (nearestOther B.reps d s) := by
          rw [← owns _ tmem]; exact Finset.mem_filter.mpr ⟨hi, own⟩
        have b := bundle_close B d δ s (nearestOther B.reps d s) hs (Ne.symm tne) dn sym (chosen _) i inB
        rw [dst] at b
        linarith [tri j i.1 s, sym i.1 s, tri s i.1 (nearestOther B.reps d s), sym i.1 (nearestOther B.reps d s),
          sym s i.1]
    calc (d j i.1)^2 ≤ (d j s + (1+δ)*KMeansConcreteBundles.other B.reps d s)^2 :=
          pow_le_pow_left₀ (nn _ _) close 2
      _ ≤ (2*M+(1+δ)*T)^2*V := claude_sq_add _ _ _ _ _ (nn _ _) (by positivity) (by positivity) (by positivity) Vn a2 L2

#print axioms claude_backup_price

section Backup
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

theorem claude_backup_whole (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (s t : κ) :
    whole (blocks F S owner) (F.filter (fun i => owner i = some s ∨ owner i = some t)) := by
  intro B hB
  rcases (block_mem F S owner B).mp hB with ⟨u, _, rfl⟩ | ⟨i, hi, rfl⟩
  · by_cases hu : u = s ∨ u = t
    · left
      intro x hx
      obtain ⟨hxF, hxo⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
      rcases hu with rfl | rfl
      · exact Or.inl hxo
      · exact Or.inr hxo
    · right
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨_, hxo⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, h⟩ := Finset.mem_filter.mp hx'
      rw [hxo] at h
      rcases h with h | h
      · exact hu (Or.inl (Option.some.inj h))
      · exact hu (Or.inr (Option.some.inj h))
  · obtain ⟨_, hio⟩ := Finset.mem_filter.mp hi
    right
    rw [Finset.disjoint_singleton_left]
    intro h
    obtain ⟨_, h'⟩ := Finset.mem_filter.mp h
    rw [hio] at h'
    rcases h' with h' | h' <;> exact (Option.some_ne_none _ h'.symm).elim

theorem claude_backup_mass (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (y : Point ι) (Δ : ℕ)
    (dp : 0 < Δ) (even : Even Δ) (o : ι → ℕ) (a : κ → ℕ) (mpos : ∀ u ∈ S, 0 < mass F owner y u)
    (s t : κ) (hs : s ∈ S) (ht : t ∈ S) (case : (t = s ∧ a s = 0) ∨ t ≠ s) :
    1 ≤ 1/(Δ:ℚ) * ∑ i ∈ F.filter (fun i => owner i = some s ∨ owner i = some t), handoff F owner y Δ o a i := by
  have dq : (0:ℚ) < Δ := by exact_mod_cast dp
  have bt := bundle_total F S owner y Δ o a mpos
  rcases case with ⟨rfl, a0⟩ | tne
  · have e : F.filter (fun i => owner i = some t ∨ owner i = some t) = pieces F owner (some t) := by
      ext i
      simp [pieces]
    rw [e, bt t hs, a0]
    simp [clipped]
    field_simp
    exact le_rfl
  · have e : F.filter (fun i => owner i = some s ∨ owner i = some t) =
        pieces F owner (some s) ∪ pieces F owner (some t) := by
      ext i
      simp [pieces, Finset.mem_union, Finset.mem_filter, and_or_left]
    have disj : Disjoint (pieces F owner (some s)) (pieces F owner (some t)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      exact tne (Option.some.inj this).symm
    rw [e, Finset.sum_union disj, bt s hs, bt t ht]
    have c1 : clipped Δ (a s) ≤ Δ/2 := min_le_right _ _
    have c2 : clipped Δ (a t) ≤ Δ/2 := min_le_right _ _
    obtain ⟨m, hm⟩ := even
    have h : Δ ≤ (Δ - clipped Δ (a s)) + (Δ - clipped Δ (a t)) := by omega
    have h' : (Δ:ℚ) ≤ ((Δ - clipped Δ (a s) : ℕ) : ℚ) + ((Δ - clipped Δ (a t) : ℕ) : ℚ) := by exact_mod_cast h
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ dq]
    linarith
end Backup

section Assembly
attribute [local instance high] claudeLabelDecEq

/-- All premises of `gridFromActivations` for the actual Stage A table and Stage B plans,
on a hard restriction, for the fixed data `labels := B.facilities`, `S := B.reps`,
`owner := B.owner`, piece sizes `heft`, deficits `c` and `floor := lpFloor`. -/
theorem claude_stage_data {X : Type} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ)
    (dp : 0<Δ) (even : Even Δ)
    (W : Assignment (fun (j:C) (i:G) => d j i) k) (h : ℚ) (hp : 0<h) (h1 : h<1) (P : Parameters Δ h)
    (separated : ∀ i j,d i j=0 → i=j) (hard : ¬(C ⊆ G ∧ C.card≤k))
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j) (tri : ∀ i j k,d i j≤d i k+d j k) :
    let B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ
    let y := fun p : KMeansNearestPieces.Label X => heft p.2
    ∃ (n : Counts (Id (KMeansNearestPieces.Label X) X) X)
      (p : X → Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X)),
      (∀ i ∈ pieces B.facilities B.owner none, n.opening (Id.direct i) ≤ Δ) ∧
      rawMass B.facilities B.reps B.owner Δ (fun i => n.opening (Id.direct i))
          (incomingCount (coordinates B.facilities B.reps B.owner) n.activation) ≤
        k-P.γ*(∑ s ∈ B.reps,deficit B.unit B.owner y s)+3/Δ ∧
      4*(∑ s ∈ B.reps,((incomingCount (coordinates B.facilities B.reps B.owner) n.activation s:ℚ)/Δ-
          (1+P.γ)*deficit B.unit B.owner y s)^2) ≤ P.γ*(∑ s ∈ B.reps,deficit B.unit B.owner y s) ∧
      (∀ j ∈ C, weightsValid (p j)) ∧
      (∀ j ∈ C, supplied B.facilities (blocks B.facilities B.reps B.owner) (1/(Δ:ℚ))
        (handoff B.facilities B.owner y Δ (fun i => n.opening (Id.direct i))
          (incomingCount (coordinates B.facilities B.reps B.owner) n.activation)) (fun i => (d j i.1)^2) (p j)) ∧
      (∑ j ∈ C,startClient B.facilities (1/(Δ:ℚ))
        (handoff B.facilities B.owner y Δ (fun i => n.opening (Id.direct i))
          (incomingCount (coordinates B.facilities B.reps B.owner) n.activation)) (fun i => (d j i.1)^2) (p j)) ≤
        (1+h)*∑ j ∈ C,max (fraction d C G k W j) (lpFloor d C G k W h) := by
  intro B y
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
  have hrep0 : ∀ j, ∃ s, j ∈ C → s ∈ B.reps ∧ B.floorCost s ≤ B.floorCost j ∧
      (d s j)^2 ≤ 4*P.M^2*B.floorCost j := by
    intro j
    by_cases hj : j ∈ C
    · obtain ⟨s, hs, h1, h2⟩ := (client j hj).2.2
      exact ⟨s, fun _ => ⟨hs, h1, h2⟩⟩
    · exact ⟨j, fun h => absurd h hj⟩
  choose rep hrep using hrep0
  let near : X → Prop := fun j => ¬ (P.T^2*B.floorCost j < (farScale B d y (rep j))^2)
  obtain ⟨n, valid, sumA, penA, raw⟩ := claude_stage_a d C G k Δ dp W h hp (by linarith) P separated hard
    diag sym nn tri near rep (fun j hj nj => ⟨(hrep j hj).1, (hrep j hj).2.1, (hrep j hj).2.2, not_not.mp nj⟩)
  have valid' : n.valid (coordinates B.facilities B.reps B.owner) (targets B.reps B.unit B.owner)
      (fun e => (Δ:ℚ)*wt B.unit B.owner y P.γ e) := valid
  have unitsY : ∀ t, ∀ i ∈ B.unit t, 0 ≤ y i := fun t i hi => yn i (geo.units_in t hi)
  have zeroA : ∀ s ∈ B.reps, deficit B.unit B.owner y s = 0 →
      incomingCount (coordinates B.facilities B.reps B.owner) n.activation s = 0 := by
    intro s _ z
    exact Finset.sum_eq_zero (claude_zero_activation B.facilities B.reps B.unit B.owner y P.γ Δ n s valid'
      (unitsY s) z)
  have retain : ∀ s, ∃ A' : Id (KMeansNearestPieces.Label X) X → ℕ, (∀ e, A' e ≤ n.activation e s) ∧
      ∑ e ∈ coordinates B.facilities B.reps B.owner, A' e =
        clipped Δ (incomingCount (coordinates B.facilities B.reps B.owner) n.activation s) :=
    fun s => claude_retain _ _ _ (min_le_left _ _)
  choose Astar hAstar using retain
  let tOf : X → X := fun s => if deficit B.unit B.owner y s = 0 then s else nearestOther B.reps d s
  let H : X → Finset (KMeansNearestPieces.Label X) := fun j =>
    B.facilities.filter (fun i => B.owner i = some (rep j) ∨ B.owner i = some (tOf (rep j)))
  let nearP : X → Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X) := fun j =>
    Plan.near (H j) ((B.unit j).filter (fun i => B.owner i ≠ none))
      (fun i => if i ∈ B.unit j ∧ B.owner i = none then 1/(Δ:ℚ) * (n.nominal (Id.direct i) : ℚ) else 0)
      ((2*P.M+(1+P.δ)*P.T)^2*B.floorCost j) P.ν
  let farP : X → Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X) := fun j =>
    Plan.far (B.facilities.image (claudeGroup B.owner)) (claudeGroup B.owner) (Sum.inl (rep j))
      (fun k => if k = Sum.inl (rep j) then 1/(Δ:ℚ) *
          ((Δ - clipped Δ (incomingCount (coordinates B.facilities B.reps B.owner) n.activation (rep j)) : ℕ) : ℚ)
        else 1/(Δ:ℚ) * ∑ e ∈ coordinates B.facilities B.reps B.owner with
          claudeStarGroup (nearestOther B.reps d) e = k, (Astar (rep j) e : ℚ))
      (Sum.elim (fun t => (unitRadius (B.bundle t) d j)^2) (fun i => (d j i.1)^2))
  let p : X → Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X) := fun j =>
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
    · have pj : p j = nearP j := if_pos nj
      have oj : obj j = nearObjective (B.unit j) B.facilities B.reps B.unit B.owner y (fun p => (d j p.1)^2)
          (1/(Δ:ℚ)) (1-1/(P.δ*P.M)) ((2*P.M+(1+P.δ)*P.T)^2*B.floorCost j) P.ν := if_pos nj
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
          exact ⟨if_pos dz, zeroA _ hs dz⟩
        · right
          have ht : tOf (rep j) = nearestOther B.reps d (rep j) := if_neg dz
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
    · have pj : p j = farP j := if_neg nj
      have oj : obj j = farObjective B.facilities B.reps B.unit B.owner y (fun p => (d j p.1)^2)
          (supplierPrice (fun p => (d j p.1)^2) (fun t => (unitRadius (B.bundle t) d j)^2)
            (nearestOther B.reps d)) (rep j) (1/(Δ:ℚ)) (1-1/(P.δ*P.M)) := if_neg nj
      rw [pj, oj]
      have selfNear : nearestOther B.reps d (rep j) = rep j → deficit B.unit B.owner y (rep j) = 0 := by
        intro self
        have no := claude_nearest_self B.reps d (rep j) self
        unfold deficit
        apply Finset.sum_eq_zero
        intro i hi
        obtain ⟨inU, ne⟩ := Finset.mem_filter.mp hi
        have hb : i ∈ B.bundle (rep j) := by
          rw [chosen, KMeansConcreteBundles.bundle, if_neg no]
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
  refine ⟨n, p, ?_, raw, ?_, fun j hj => (per j hj).1, fun j hj => (per j hj).2.1, ?_⟩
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
  · by_cases c0 : ∑ s ∈ B.reps, deficit B.unit B.owner y s = 0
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
  · have total : (∑ j ∈ C, startClient B.facilities (1/(Δ:ℚ))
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
end Assembly

#print axioms claude_stage_data
#print axioms claude_sq_add
#print axioms claude_piece_facts
end
end KMeansLP
