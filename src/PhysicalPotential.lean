import PhysicalRound
import SquaredRounding

/-! The cap of (11) is computed from the actual full sites. Equations
(13) and (14) are proved from finite sets of old copies and explicit
retention rules. -/
namespace KMeansPhysicalCopies
open KMeansSquared
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

def fullSites (A : Finset (Copy F Δ)) : Finset F :=
  (A.image Prod.fst).filter (fun s => slots Δ s ⊆ A)

theorem mem_fullSites (A : Finset (Copy F Δ)) (s : F) (hd : 0 < Δ) :
    s ∈ fullSites A ↔ slots Δ s ⊆ A := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(s,⟨0,hd⟩),h ((mem_slots ..).mpr rfl),rfl⟩,h⟩

def capValues (A : Finset (Copy F Δ)) (radiusCap : ℝ) (price : F → ℝ) :=
  insert radiusCap ((fullSites A).image price)

def physicalCap (A : Finset (Copy F Δ)) (radiusCap : ℝ) (price : F → ℝ) :=
  (capValues A radiusCap price).min' (Finset.insert_nonempty ..)

theorem cap_mono (A A' : Finset (Copy F Δ)) (radiusCap : ℝ) (price : F → ℝ)
    (hd : 0 < Δ) (persistent : ∀ s, slots Δ s ⊆ A → slots Δ s ⊆ A') :
    physicalCap A' radiusCap price ≤ physicalCap A radiusCap price := by
  apply Finset.min'_subset
  apply Finset.insert_subset_insert
  apply Finset.image_mono
  intro s hs
  exact (mem_fullSites _ _ hd).mpr (persistent s ((mem_fullSites _ _ hd).mp hs))

theorem cap_full (A : Finset (Copy F Δ)) (s : F) (radiusCap : ℝ) (price : F → ℝ)
    (hd : 0 < Δ) (full : slots Δ s ⊆ A) : physicalCap A radiusCap price ≤ price s :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((mem_fullSites _ _ hd).mpr full)))

/-- Every outcome of the physical round improves the old cap and gives a
backup at every reset site. This includes resets caused by forced sources. -/
theorem round_caps (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (hd : 0 < Δ) (size : Δ ≤ A.card)
    (degree : ∀ i ∈ A, (inbound A G i).card=Δ ∧ own A i ⊆ inbound A G i)
    (radiusCap : ℝ) (price : F → ℝ) :
    physicalCap (update A G B w) radiusCap price ≤ physicalCap A radiusCap price ∧
    ∀ s ∈ resetAt A G B w, physicalCap (update A G B w) radiusCap price ≤ price s := by
  refine ⟨cap_mono _ _ _ _ hd (transition_valid A ∅ G B w size (Finset.empty_subset _) degree).2.2,?_⟩
  intro s hs
  apply cap_full _ _ _ _ hd
  intro i hi
  exact (mem_next ..).mpr (.inr ((mem_slots _ _).mp hi ▸ hs))

/-- Own-group edges imply that resetting h's site in a full update
removes no additional old identities outside its outgoing set. -/
theorem single_remaining (A S : Finset (Copy F Δ)) (G : Graph F Δ) (h : Copy F Δ)
    (live : S ⊆ A) (source : h ∈ A)
    (ownEdge : ∀ i ∈ A, own A i ⊆ inbound A G i) :
    oldSurvivors S (outgoing A G h) {h.1} = S \ outgoing A G h := by
  ext i
  constructor
  · intro hi; exact Finset.mem_sdiff.mpr ((mem_old ..).mp hi).1
  · intro hi
    have mem := Finset.mem_sdiff.mp hi
    apply (mem_old ..).mpr
    refine ⟨mem,?_⟩
    intro same
    have eq := Finset.mem_singleton.mp same
    have orig : h ∈ own A i := Finset.mem_inter.mpr ⟨source,(mem_slots ..).mpr eq.symm⟩
    have edge := ((in_inbound ..).mp (ownEdge i (live mem.1) orig)).2
    exact mem.2 (Finset.mem_filter.mpr ⟨live mem.1,edge⟩)

def oldMass {T : Type*} (g : ℝ) (S : Finset T) := g*(S.card:ℝ)
def oldCost {T : Type*} (g : ℝ) (price : T → ℝ) (S : Finset T) := ∑ i ∈ S, g*price i

def frozenValue {T : Type*} (g m B b : ℝ) (price : T → ℝ) (S : Finset T) :=
  potential m B (oldMass g S) (oldCost g price S) b

/-- External action (13), including singleton chunks. The erasures are
the actual intersection of the old support with the specified target set. -/
theorem external_action {T : Type*} [DecidableEq T] (S E : Finset T) (price : T → ℝ)
    (g m B b b' cH : ℝ) (hg : 0 ≤ g) (unit : oldMass g S ≤ 1)
    (backup : b' ≤ min b cH) :
    let D := S ∩ E
    let δ := oldMass g D
    let Y := oldCost g price D
    let a := 1+m+B*oldMass g S
    frozenValue g m B b' price (S \ E) - frozenValue g m B b price S ≤
      δ*min b cH-a*Y-B*δ*(oldCost g price S-Y) := by
  let D := S ∩ E
  have sub : D ⊆ S := Finset.inter_subset_left
  have diff : S \ E = S \ D := by ext i; simp [D]
  have size : ((S \ D).card:ℝ) + D.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have M : oldMass g (S \ D) = oldMass g S - oldMass g D := by
    dsimp only [oldMass]; linarith only [congrArg (g*·) size]
  have V : oldCost g price (S \ D) = oldCost g price S - oldCost g price D :=
    eq_sub_of_add_eq (Finset.sum_sdiff sub)
  have nonneg : 0 ≤ oldMass g D := mul_nonneg hg (Nat.cast_nonneg _)
  have cap := mul_le_mul_of_nonneg_left backup (show 0≤1-oldMass g S+oldMass g D by linarith)
  have dec := mul_le_mul_of_nonneg_left (min_le_left b cH) (sub_nonneg.mpr unit)
  change frozenValue g m B b' price (S \ E) - frozenValue g m B b price S ≤
    oldMass g D * min b cH - (1+m+B*oldMass g S)*oldCost g price D -
      B*oldMass g D*(oldCost g price S-oldCost g price D)
  unfold frozenValue potential
  rw [diff,M,V]
  linarith only [cap,dec]

def cheapSurvivors {T : Type*} [DecidableEq T] (S E : Finset T) (price : T → ℝ) (a cH : ℝ) :=
  (S \ E).filter (fun i => a*price i < cH)

/-- Internal action (14). Its analysis-only discard is exactly the
strict cost filter used in the manuscript. -/
theorem internal_action {T : Type*} [DecidableEq T] (S E : Finset T) (price : T → ℝ)
    (g m B b' cH : ℝ) (hg : 0 ≤ g) (hB : 0 ≤ B)
    (unit : oldMass g S ≤ 1) (nonneg : ∀ i ∈ S, 0 ≤ price i) (backup : b' ≤ cH) :
    let a := 1+m+B*oldMass g S
    let K := cheapSurvivors S E price a cH
    frozenValue g m B b' price K ≤ cH-∑ i ∈ S \ E, g*max (cH-a*price i) 0 := by
  let a := 1+m+B*oldMass g S
  let K := cheapSurvivors S E price a cH
  have sub : K ⊆ S := (Finset.filter_subset ..).trans Finset.sdiff_subset
  have mass := mul_le_mul_of_nonneg_left (show (K.card:ℝ) ≤ S.card by exact_mod_cast Finset.card_le_card sub) hg
  change oldMass g K ≤ oldMass g S at mass
  have pos : 0 ≤ oldCost g price K := Finset.sum_nonneg fun i hi => mul_nonneg hg (nonneg i (sub hi))
  have term := mul_le_mul_of_nonneg_right (show 1+m+B*oldMass g K ≤ a by
    dsimp only [a]; linarith only [mul_le_mul_of_nonneg_left mass hB]) pos
  have cap := mul_le_mul_of_nonneg_left backup (sub_nonneg.mpr (mass.trans unit))
  have identify : (∑ i ∈ S \ E, g*max (cH-a*price i) 0) = ∑ i ∈ K, g*(cH-a*price i) := by
    change _ = ∑ i ∈ (S \ E).filter (fun i => a*price i < cH), g*(cH-a*price i)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a*price i<cH
    · simp [h,max_eq_left (sub_nonneg.mpr h.le)]
    · simp [h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  have rearr : (∑ i ∈ K, g*(cH-a*price i)) = oldMass g K*cH-a*oldCost g price K := by
    simp_rw [show ∀ i, g*(cH-a*price i)=g*cH-a*(g*price i) by intro i; ring]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum K (fun i => g*price i) a]
    simp [oldMass,oldCost]; ring
  change frozenValue g m B b' price K ≤ cH-∑ i ∈ S \ E, g*max (cH-a*price i) 0
  rw [identify,rearr]
  unfold frozenValue potential
  linarith only [term,cap]

#print axioms round_caps
#print axioms single_remaining
#print axioms external_action
#print axioms internal_action
end
end KMeansPhysicalCopies
