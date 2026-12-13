import ReplayLeaf
import GlobalCover

/-! # Soundness of the tree walk, the skeleton with holes, and the slab theorem

`accepts_sound`: an accepted serialized subtree certifies the region of its root.
`slab_certified`: an accepted skeleton whose holes are all certified certifies
the original clock slab `KMeansCentered.slab i` of `GlobalCover.lean`. -/
namespace KReplay
open KMeansCentered

noncomputable section
attribute [local irreducible] K Q QQ KQ KK KQKK K2 K12

theorem region_of {b : Box} {p : Fin 4 → ℝ}
    (h0 : (b.xl:ℝ) ≤ p 0 * Q ∧ p 0 * Q ≤ b.xh) (h1 : (b.vl:ℝ) ≤ p 1 * Q ∧ p 1 * Q ≤ b.vh)
    (h2 : (b.ul:ℝ) ≤ p 2 * Q ∧ p 2 * Q ≤ b.uh) (h3 : (b.zl:ℝ) ≤ p 3 * Q ∧ p 3 * Q ≤ b.zh) :
    ∀ i, (region b i).holds (p i) := by
  have hq := Q_pos
  have one (l h : ℕ) (x : ℝ) (hx : (l:ℝ) ≤ x * Q ∧ x * Q ≤ h) :
      (KMeansBox.Box.mk ((l:ℚ)/Q) ((h:ℚ)/Q)).holds x := by
    simp only [KMeansBox.Box.holds]; push_cast
    exact ⟨(div_le_iff₀ hq).mpr hx.1, (le_div_iff₀ hq).mpr hx.2⟩
  intro i
  fin_cases i
  · exact one _ _ _ h0
  · exact one _ _ _ h1
  · exact one _ _ _ h2
  · exact one _ _ _ h3

theorem splitBox_valid (b : Box) (hv : b.valid) (axis : ℕ) (right : Bool) :
    (splitBox b axis right).valid := by
  obtain ⟨xlh, xhQ, vlh, vhQ, ulh, uhQ, zlh, zhQ⟩ := hv
  rcases axis with _ | _ | _ | axis <;> cases right <;> simp only [splitBox, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨(mid_le _ _ xlh).1, (mid_le _ _ xlh).2.trans xhQ, vlh, vhQ, ulh, uhQ, zlh, zhQ⟩
  · exact ⟨(mid_le _ _ xlh).2, xhQ, vlh, vhQ, ulh, uhQ, zlh, zhQ⟩
  · exact ⟨xlh, xhQ, (mid_le _ _ vlh).1, (mid_le _ _ vlh).2.trans vhQ, ulh, uhQ, zlh, zhQ⟩
  · exact ⟨xlh, xhQ, (mid_le _ _ vlh).2, vhQ, ulh, uhQ, zlh, zhQ⟩
  · exact ⟨xlh, xhQ, vlh, vhQ, (mid_le _ _ ulh).1, (mid_le _ _ ulh).2.trans uhQ, zlh, zhQ⟩
  · exact ⟨xlh, xhQ, vlh, vhQ, (mid_le _ _ ulh).2, uhQ, zlh, zhQ⟩
  · exact ⟨xlh, xhQ, vlh, vhQ, ulh, uhQ, (mid_le _ _ zlh).1, (mid_le _ _ zlh).2.trans zhQ⟩
  · exact ⟨xlh, xhQ, vlh, vhQ, ulh, uhQ, (mid_le _ _ zlh).2, zhQ⟩

theorem split_cover (b : Box) (axis : ℕ) (p : Fin 4 → ℝ) (hp : ∀ i, (region b i).holds (p i)) :
    (∀ i, (region (splitBox b axis false) i).holds (p i)) ∨
    (∀ i, (region (splitBox b axis true) i).holds (p i)) := by
  obtain ⟨h0, h1, h2, h3⟩ := in_region hp
  rcases axis with _ | _ | _ | axis <;> simp only [splitBox, Bool.false_eq_true, ite_false, ite_true]
  · rcases le_total (p 0 * Q) (mid b.xl b.xh : ℝ) with h | h
    · exact Or.inl (region_of ⟨h0.1, h⟩ h1 h2 h3)
    · exact Or.inr (region_of ⟨h, h0.2⟩ h1 h2 h3)
  · rcases le_total (p 1 * Q) (mid b.vl b.vh : ℝ) with h | h
    · exact Or.inl (region_of h0 ⟨h1.1, h⟩ h2 h3)
    · exact Or.inr (region_of h0 ⟨h, h1.2⟩ h2 h3)
  · rcases le_total (p 2 * Q) (mid b.ul b.uh : ℝ) with h | h
    · exact Or.inl (region_of h0 h1 ⟨h2.1, h⟩ h3)
    · exact Or.inr (region_of h0 h1 ⟨h, h2.2⟩ h3)
  · rcases le_total (p 3 * Q) (mid b.zl b.zh : ℝ) with h | h
    · exact Or.inl (region_of h0 h1 h2 ⟨h3.1, h⟩)
    · exact Or.inr (region_of h0 h1 h2 ⟨h, h3.2⟩)

theorem certified_of_split (b : Box) (axis : ℕ) (e f : Bool)
    (hl : Certified (region (splitBox b axis false)) e f)
    (hr : Certified (region (splitBox b axis true)) e f) : Certified (region b) e f := by
  intro p hp hu hz hw ho ht
  rcases split_cover b axis p hp with h | h
  · exact hl p h hu hz hw ho ht
  · exact hr p h hu hz hw ho ht

theorem splitClock_eq (b : Box) (axis : ℕ) (right : Bool) :
    splitClock b (clockOf b) axis right = clockOf (splitBox b axis right) := by
  rcases axis with _ | _ | _ | axis <;> cases right <;> rfl

theorem leafCheck_sound (e f : Bool) (b : Box) (hv : b.valid) (nat : Bool) (t t' : ℕ)
    (h : leafCheck e f b (clockOf b) nat t t' = true) : Certified (region b) e f := by
  simp only [leafCheck, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨ht, ht'⟩, hc⟩ := h
  cases nat
  · simp only [Bool.false_eq_true, ite_false] at hc
    exact cenCheck_sound b hv e f t t' ht ht' hc
  · simp only [ite_true] at hc
    exact natCheck_sound b hv e f t t' ht ht' hc

/-! ## The preorder walk -/

def RecSound (e f : Bool) (rec : Box → Clock → List ℕ → Option (List ℕ)) : Prop :=
  ∀ b s s', b.valid → rec b (clockOf b) s = some s' → Certified (region b) e f

theorem step_sound (e f : Bool) (rec : Box → Clock → List ℕ → Option (List ℕ))
    (hrec : RecSound e f rec) : RecSound e f (step e f rec) := by
  intro b s s' hv h
  cases s with
  | nil => simp [step] at h
  | cons c s =>
    simp only [step] at h
    by_cases c88 : Nat.beq c 88 = true
    · rw [ite_eq_left c88] at h
      by_cases hx : extCheck b e f = true
      · exact extCheck_sound b e f hx
      · rw [ite_eq_right hx] at h; cases h
    rw [ite_eq_right c88] at h
    by_cases c84 : Nat.beq c 84 = true
    · rw [ite_eq_left c84] at h
      by_cases hx : tubeCheck b e f = true
      · exact tubeCheck_sound b hv e f hx
      · rw [ite_eq_right hx] at h; cases h
    rw [ite_eq_right c84] at h
    by_cases cl : (Nat.beq c 77 || Nat.beq c 78) = true
    · rw [ite_eq_left cl] at h
      cases r1 : readTan s with
      | none => rw [r1] at h; cases h
      | some p1 =>
        rw [r1] at h
        obtain ⟨t, s1⟩ := p1
        cases r2 : readTan s1 with
        | none => simp only [r2] at h; cases h
        | some p2 =>
          obtain ⟨t', s2⟩ := p2
          simp only [r2] at h
          by_cases hl : leafCheck e f b (clockOf b) (Nat.beq c 78) t t' = true
          · exact leafCheck_sound e f b hv _ t t' hl
          · rw [ite_eq_right hl] at h; cases h
    rw [ite_eq_right cl] at h
    by_cases cs : (Nat.ble 65 c && Nat.blt c 69) = true
    · rw [ite_eq_left cs] at h
      cases r1 : rec (splitBox b (Nat.sub c 65) false) (splitClock b (clockOf b) (Nat.sub c 65) false) s with
      | none => rw [r1] at h; cases h
      | some s1 =>
        rw [r1] at h
        simp only at h
        rw [splitClock_eq] at r1 h
        apply certified_of_split b (Nat.sub c 65) e f
        · exact hrec _ _ _ (splitBox_valid b hv _ false) r1
        · exact hrec _ _ _ (splitBox_valid b hv _ true) h
    · rw [ite_eq_right cs] at h; cases h

theorem checkTree_succ (e f : Bool) (n : ℕ) (b : Box) (C : Clock) (s : List ℕ) :
    checkTree e f (n+1) b C s = step e f (checkTree e f n) b C s := by
  show Nat.rec (motive := fun _ => Box → Clock → List ℕ → Option (List ℕ))
    (fun _ _ _ => none) (fun _ rec => step e f rec) (Nat.succ n) b C s = _
  rfl

theorem checkTree_sound (e f : Bool) : ∀ n, RecSound e f (checkTree e f n)
  | 0 => fun b s s' _ h => by
    have : checkTree e f 0 b (clockOf b) s = none := rfl
    rw [this] at h; cases h
  | n+1 => fun b s s' hv h => by
    rw [checkTree_succ] at h
    exact step_sound e f _ (checkTree_sound e f n) b s s' hv h

/-- An accepted serialized subtree certifies the region of its (valid) root box. -/
theorem accepts_sound (e f : Bool) (b : Box) (s : String) (hv : b.valid) (h : accepts e f b s = true) :
    Certified (region b) e f := by
  unfold accepts at h
  split at h
  · rename_i heq
    exact checkTree_sound e f 64 b _ _ hv heq
  · cases h

/-- A Boolean validity test for boxes, so that closing theorems can discharge validity by `decide +kernel`. -/
def Box.validB (b : Box) : Bool :=
  Nat.ble b.xl b.xh && Nat.ble b.xh Q && Nat.ble b.vl b.vh && Nat.ble b.vh Q &&
  Nat.ble b.ul b.uh && Nat.ble b.uh Q && Nat.ble b.zl b.zh && Nat.ble b.zh Q

theorem Box.valid_of_validB (b : Box) (h : b.validB = true) : b.valid := by
  simp only [Box.validB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- `accepts_sound` with the validity of the root box given as a Boolean test. -/
theorem accepts_sound_b (e f : Bool) (b : Box) (s : String) (hv : b.validB = true)
    (h : accepts e f b s = true) : Certified (region b) e f :=
  accepts_sound e f b s (Box.valid_of_validB b hv) h

/-! ## Skeleton with holes -/

def AllCert (e f : Bool) : List Box → Prop
  | [] => True
  | h :: hs => Certified (region h) e f ∧ AllCert e f hs

theorem allCert_nil (e f : Bool) : AllCert e f [] := trivial
theorem allCert_cons {e f : Bool} {b : Box} {hs : List Box} (h : Certified (region b) e f)
    (t : AllCert e f hs) : AllCert e f (b :: hs) := ⟨h, t⟩

theorem allCert_mem {e f : Bool} : ∀ {hs : List Box}, AllCert e f hs → ∀ h ∈ hs, Certified (region h) e f
  | [], _, _, hm => by cases hm
  | _ :: _, ⟨c, rest⟩, _, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact c
    · exact allCert_mem rest _ hm

def SkelSound (e f : Bool) (rec : Box → Clock → List ℕ × List Box → Option (List ℕ × List Box)) : Prop :=
  ∀ b s hs r, b.valid → (∀ h ∈ hs, Certified (region h) e f) → rec b (clockOf b) (s, hs) = some r →
    Certified (region b) e f ∧ ∀ h ∈ r.2, Certified (region h) e f

theorem none_sound (e f : Bool) : RecSound e f (fun _ _ _ => none) := by
  intro b s s' _ h; cases h

theorem stepSkel_sound (e f : Bool) (rec : Box → Clock → List ℕ × List Box → Option (List ℕ × List Box))
    (hrec : SkelSound e f rec) : SkelSound e f (stepSkel e f rec) := by
  intro b s hs r hv hall h
  cases s with
  | nil => simp [stepSkel] at h
  | cons c s =>
    simp only [stepSkel] at h
    by_cases c72 : Nat.beq c 72 = true
    · rw [ite_eq_left c72] at h
      cases hs with
      | nil => simp at h
      | cons hb hs =>
        simp only at h
        by_cases eq : (hb == b) = true
        · rw [ite_eq_left eq] at h
          cases h
          have hbb : hb = b := beq_iff_eq.mp eq
          refine ⟨hbb ▸ hall hb List.mem_cons_self, fun h' hm => hall h' (List.mem_cons_of_mem _ hm)⟩
        · rw [ite_eq_right eq] at h; cases h
    rw [ite_eq_right c72] at h
    cases hstep : step e f (fun _ _ _ => none) b (clockOf b) (c :: s) with
    | some s' =>
      rw [hstep] at h
      cases h
      exact ⟨step_sound e f _ (none_sound e f) b _ _ hv hstep, hall⟩
    | none =>
      rw [hstep] at h
      simp only at h
      by_cases cs : (Nat.ble 65 c && Nat.blt c 69) = true
      · rw [ite_eq_left cs] at h
        cases r1 : rec (splitBox b (Nat.sub c 65) false) (splitClock b (clockOf b) (Nat.sub c 65) false) (s, hs) with
        | none => rw [r1] at h; cases h
        | some r1v =>
          rw [r1] at h
          simp only at h
          rw [splitClock_eq] at r1 h
          obtain ⟨cl, hall1⟩ := hrec _ _ _ _ (splitBox_valid b hv _ false) hall r1
          obtain ⟨s1, hs1⟩ := r1v
          obtain ⟨cr, hall2⟩ := hrec _ _ _ _ (splitBox_valid b hv _ true) hall1 h
          exact ⟨certified_of_split b _ e f cl cr, hall2⟩
      · rw [ite_eq_right cs] at h; cases h

theorem checkSkel_succ (e f : Bool) (n : ℕ) (b : Box) (C : Clock) (s : List ℕ × List Box) :
    checkSkel e f (n+1) b C s = stepSkel e f (checkSkel e f n) b C s := by
  show Nat.rec (motive := fun _ => Box → Clock → List ℕ × List Box → Option (List ℕ × List Box))
    (fun _ _ _ => none) (fun _ rec => stepSkel e f rec) (Nat.succ n) b C s = _
  rfl

theorem checkSkel_sound (e f : Bool) : ∀ n, SkelSound e f (checkSkel e f n)
  | 0 => fun b s hs r _ _ h => by
    have : checkSkel e f 0 b (clockOf b) (s, hs) = none := rfl
    rw [this] at h; cases h
  | n+1 => fun b s hs r hv hall h => by
    rw [checkSkel_succ] at h
    exact stepSkel_sound e f _ (checkSkel_sound e f n) b s hs r hv hall h

theorem acceptsSkel_sound (e f : Bool) (b : Box) (s : String) (holes : List Box) (hv : b.valid)
    (hall : AllCert e f holes) (h : acceptsSkel e f b s holes = true) : Certified (region b) e f := by
  unfold acceptsSkel at h
  split at h
  · rename_i heq
    exact (checkSkel_sound e f 64 b _ _ _ hv (allCert_mem hall) heq).1
  · cases h

/-! ## The original clock slabs -/

theorem slabBox_valid (i : ℕ) (hi : i < 32) : (slabBox i).valid := by
  simp only [Box.valid, slabBox, Nat.mul_eq, Q]
  omega

theorem region_slab (i : Fin 32) : ∀ j, region (slabBox i.val) j = slab i j := by
  intro j
  fin_cases j <;>
  simp only [region, slabBox, slab, Nat.mul_eq, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three, Q] <;> congr 1 <;> push_cast <;> ring

/-- The closing theorem of a slab: an accepted skeleton whose holes are certified. -/
theorem slab_certified (e f : Bool) (i : Fin 32) (skel : String) (holes : List Box)
    (hk : acceptsSkel e f (slabBox i.val) skel holes = true) (hall : AllCert e f holes) :
    Certified (slab i) e f :=
  certified_transport (fun j => (region_slab i j).symm)
    (acceptsSkel_sound e f _ skel holes (slabBox_valid i.val i.isLt) hall hk)

/-! ### Token-list forms (added in the Lean 4.34.1 port)

The same soundness theorems for `acceptsN` and `acceptsSkelN` (ReplayCore), which take the token
codes as a list. The 4.34.1 replay states its shard and skeleton theorems with these, because kernel
decoding of long string literals is quadratic on Lean 4.34.1. The slab theorem they yield,
`slab_certified_n`, has the same conclusion `Certified (slab i) e f` as `slab_certified`. -/

theorem acceptsN_sound (e f : Bool) (b : Box) (s : List ℕ) (hv : b.valid) (h : acceptsN e f b s = true) :
    Certified (region b) e f := by
  unfold acceptsN at h
  split at h
  · rename_i heq
    exact checkTree_sound e f 64 b _ _ hv heq
  · cases h

theorem acceptsN_sound_b (e f : Bool) (b : Box) (s : List ℕ) (hv : b.validB = true)
    (h : acceptsN e f b s = true) : Certified (region b) e f :=
  acceptsN_sound e f b s (Box.valid_of_validB b hv) h

theorem acceptsSkelN_sound (e f : Bool) (b : Box) (s : List ℕ) (holes : List Box) (hv : b.valid)
    (hall : AllCert e f holes) (h : acceptsSkelN e f b s holes = true) : Certified (region b) e f := by
  unfold acceptsSkelN at h
  split at h
  · rename_i heq
    exact (checkSkel_sound e f 64 b _ _ _ hv (allCert_mem hall) heq).1
  · cases h

/-- The closing theorem of a slab, from a skeleton given as token codes. -/
theorem slab_certified_n (e f : Bool) (i : Fin 32) (skel : List ℕ) (holes : List Box)
    (hk : acceptsSkelN e f (slabBox i.val) skel holes = true) (hall : AllCert e f holes) :
    Certified (slab i) e f :=
  certified_transport (fun j => (region_slab i j).symm)
    (acceptsSkelN_sound e f _ skel holes (slabBox_valid i.val i.isLt) hall hk)

#print axioms accepts_sound
#print axioms slab_certified
#print axioms acceptsN_sound_b
#print axioms slab_certified_n

end
end KReplay
