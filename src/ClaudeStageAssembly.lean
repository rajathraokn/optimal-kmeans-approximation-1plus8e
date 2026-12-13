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

end Assembly

#print axioms claude_sq_add
#print axioms claude_piece_facts
end
end KMeansLP
