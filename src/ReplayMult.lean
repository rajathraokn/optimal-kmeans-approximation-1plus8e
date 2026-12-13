import ReplayClock
import FrozenSecant
import TangentBridge

/-! # The frozen multiplier: ratio clamp, table walk and secant slopes -/
namespace KReplay
open KMeansBox (RowKnot affineValue tableValue)
open private KMeansFrozen.q0 KMeansFrozen.rows KMeansFrozen.table_agrees KMeansFrozen.k19
  KMeansFrozen.Knot.val from FrozenMultiplier

noncomputable section
attribute [local irreducible] K Q QQ KQ KK KQKK K2 K12

/-! ## Rational enclosure facts for the table (checked once by the kernel) -/

def encB (a : NI) (q : ℚ) : Bool := decide (((K:ℚ) - a.L) ≤ q * Q ∧ q * Q ≤ ((a.H:ℚ) - K))

theorem encB_mem {a : NI} {q : ℚ} (h : encB a q = true) : mem a (q:ℝ) := by
  simp only [encB, decide_eq_true_eq] at h
  unfold mem; rw [lo_real, hi_real]
  obtain ⟨h1, h2⟩ := h
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

def knotOK (a : Knot) (l : RowKnot) : Bool := encB a.r l.x && encB a.v0 l.v0 && encB a.v1 l.v1
def segOK (a : Knot) (l r : RowKnot) : Bool :=
  encB a.s0 (KMeansCentered.affineSlope false l r) && encB a.s1 (KMeansCentered.affineSlope true l r) &&
    decide (l.x < r.x)

def corr : List Knot → RowKnot → List RowKnot → Bool
  | [a], l, [] => knotOK a l
  | a :: b :: rest, l, r :: rs => knotOK a l && segOK a l r && corr (b :: rest) r rs
  | _, _, _ => false

def lastX : RowKnot → List RowKnot → ℚ
  | l, [] => l.x
  | _, r :: rs => lastX r rs

theorem corr_frozen : corr knots KMeansFrozen.q0 KMeansFrozen.rows = true := by decide +kernel
theorem lastX_frozen : lastX KMeansFrozen.q0 KMeansFrozen.rows = 10 := by decide +kernel
theorem q0x : KMeansFrozen.q0.x = 0 := by decide +kernel
theorem q1x : ∃ r rs, KMeansFrozen.rows = r :: rs ∧ (0:ℚ) < r.x := ⟨_, _, rfl, by decide +kernel⟩
theorem lastKnot_r : lastKnot.r = ⟨K - 171798691840, K + 171798691840⟩ := by decide +kernel
theorem lastKnot_v0 : lastKnot.v0 = ⟨K - 158741991260, K + 158741991261⟩ := by decide +kernel
theorem lastKnot_v1 : lastKnot.v1 = ⟨K - 517285861130, K + 517285861131⟩ := by decide +kernel

theorem knotOK_mem {a : Knot} {l : RowKnot} (h : knotOK a l = true) (e : Bool) :
    mem a.r (l.x:ℝ) ∧ mem (a.val e) (l.val e : ℝ) := by
  simp only [knotOK, Bool.and_eq_true] at h
  refine ⟨encB_mem h.1.1, ?_⟩
  cases e
  · simpa [Knot.val, RowKnot.val] using! encB_mem h.1.2
  · simpa [Knot.val, RowKnot.val] using! encB_mem h.2

theorem segOK_mem {a : Knot} {l r : RowKnot} (h : segOK a l r = true) (e : Bool) :
    mem (a.slope e) (KMeansCentered.affineSlope e l r : ℝ) ∧ l.x < r.x := by
  simp only [segOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.2⟩
  cases e
  · simpa [Knot.slope] using! encB_mem h.1.1
  · simpa [Knot.slope] using! encB_mem h.1.2

theorem corr_head {b : Knot} {rest : List Knot} {l : RowKnot} {rs : List RowKnot}
    (h : corr (b :: rest) l rs = true) : knotOK b l = true := by
  cases rest <;> cases rs <;> simp_all [corr]

/-! ## Inclusion of encoded intervals -/

def incl (big small : NI) : Prop := small.L ≤ big.L ∧ small.H ≤ big.H

theorem incl_mem {big small : NI} {x : ℝ} (h : incl big small) (hx : mem small x) : mem big x := by
  unfold mem at *; rw [lo_real, hi_real] at *
  have a : (small.L:ℝ) ≤ big.L := by exact_mod_cast h.1
  have b : (small.H:ℝ) ≤ big.H := by exact_mod_cast h.2
  constructor <;> linarith [hx.1, hx.2]

theorem incl_refl (a : NI) : incl a a := ⟨le_rfl, le_rfl⟩
theorem incl_trans {a b c : NI} (h1 : incl a b) (h2 : incl b c) : incl a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
theorem incl_hull_left (a b : NI) : incl (a.hull b) a := by
  simp only [incl, NI.hull, nmax_eq]; exact ⟨le_max_left _ _, le_max_left _ _⟩
theorem incl_hull_right (a b : NI) : incl (a.hull b) b := by
  simp only [incl, NI.hull, nmax_eq]; exact ⟨le_max_right _ _, le_max_right _ _⟩

theorem mem_between {A : NI} {y z w : ℝ} (hy : mem A y) (hz : mem A z) (h1 : y ≤ w) (h2 : w ≤ z) :
    mem A w := by
  unfold mem at *
  have hq := Q_pos
  constructor
  · nlinarith [hy.1]
  · nlinarith [hz.2]

theorem hull_between {A B : NI} {y z w : ℝ} (hy : mem A y) (hz : mem B z)
    (h : (y ≤ w ∧ w ≤ z) ∨ (z ≤ w ∧ w ≤ y)) : mem (A.hull B) w := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact mem_between (hull_left hy) (hull_right hz) a b
  · exact mem_between (hull_right hz) (hull_left hy) a b

/-! ## One step of the walk -/

/-- The accumulator after processing the segment `(a,b)`. -/
def stepAcc (e : Bool) (r : NI) (a b : Knot) (acc : NI × NI) : NI × NI :=
  if Nat.blt (Nat.add a.r.L r.H) K2 then acc
  else if Nat.blt (Nat.add b.r.H r.L) K2 then acc
  else
    let loc : NI := ⟨nmin r.L a.r.L, nmin r.H b.r.H⟩
    let value := ((a.val e).add ((a.slope e).mul (loc.sub a.r))).meet ((a.val e).hull (b.val e))
    (acc.1.hull value, acc.2.hull (a.slope e))

theorem walk_cons (e : Bool) (r : NI) (a b : Knot) (rest : List Knot) (acc : NI × NI) :
    KReplay.walk e r (a :: b :: rest) acc = KReplay.walk e r (b :: rest) (stepAcc e r a b acc) := rfl
theorem walk_nil (e : Bool) (r : NI) (acc : NI × NI) : KReplay.walk e r [] acc = acc := rfl
theorem walk_one (e : Bool) (r : NI) (a : Knot) (acc : NI × NI) : KReplay.walk e r [a] acc = acc := rfl

theorem stepAcc_incl (e : Bool) (r : NI) (a b : Knot) (acc : NI × NI) :
    incl (stepAcc e r a b acc).1 acc.1 ∧ incl (stepAcc e r a b acc).2 acc.2 := by
  unfold stepAcc
  split_ifs
  · exact ⟨incl_refl _, incl_refl _⟩
  · exact ⟨incl_refl _, incl_refl _⟩
  · exact ⟨incl_hull_left _ _, incl_hull_left _ _⟩

theorem walk_incl (e : Bool) (r : NI) : ∀ (ks : List Knot) (acc : NI × NI),
    incl (KReplay.walk e r ks acc).1 acc.1 ∧ incl (KReplay.walk e r ks acc).2 acc.2
  | [], acc => by rw [walk_nil]; exact ⟨incl_refl _, incl_refl _⟩
  | [a], acc => by rw [walk_one]; exact ⟨incl_refl _, incl_refl _⟩
  | a :: b :: rest, acc => by
    rw [walk_cons]
    have ih := walk_incl e r (b :: rest) (stepAcc e r a b acc)
    have st := stepAcc_incl e r a b acc
    exact ⟨incl_trans ih.1 st.1, incl_trans ih.2 st.2⟩

/-- Integer form of an overlap test from real inequalities. -/
theorem blt_K2_false {x y : ℕ} (h : (2:ℝ) * K ≤ x + y) : Nat.blt (Nat.add x y) K2 = false := by
  apply blt_false
  rw [Nat.add_eq, K2_eq]
  intro hc
  have : ((x + y : ℕ):ℝ) < ((2 * K : ℕ):ℝ) := by exact_mod_cast hc
  push_cast at this; linarith

theorem affine_eq (e : Bool) (l r' : RowKnot) (u : ℝ) (lt : (l.x:ℝ) < r'.x) :
    affineValue e u l r' = (l.val e : ℝ) + (KMeansCentered.affineSlope e l r' : ℝ) * (u - l.x) := by
  simp only [affineValue, KMeansCentered.affineSlope]
  push_cast
  have : (r'.x:ℝ) - l.x ≠ 0 := by linarith
  field_simp

theorem affine_between (e : Bool) (l r' : RowKnot) (u : ℝ) (h1 : (l.x:ℝ) ≤ u) (h2 : u ≤ r'.x)
    (lt : (l.x:ℝ) < r'.x) :
    ((l.val e : ℝ) ≤ affineValue e u l r' ∧ affineValue e u l r' ≤ r'.val e) ∨
      ((r'.val e : ℝ) ≤ affineValue e u l r' ∧ affineValue e u l r' ≤ l.val e) := by
  simp only [affineValue]
  have d : (0:ℝ) < r'.x - l.x := by linarith
  set f := (u - l.x) / (r'.x - l.x) with hf
  have f0 : 0 ≤ f := div_nonneg (by linarith) d.le
  have f1 : f ≤ 1 := (div_le_one d).mpr (by linarith)
  have e1 : (u - (l.x:ℝ)) * ((r'.val e:ℝ) - l.val e) / ((r'.x:ℝ) - l.x) = f * ((r'.val e:ℝ) - l.val e) := by
    rw [hf]; ring
  rw [e1]
  rcases le_total (l.val e : ℝ) (r'.val e) with h | h
  · left
    have := mul_le_mul_of_nonneg_right f1 (sub_nonneg.mpr h)
    have := mul_nonneg f0 (sub_nonneg.mpr h)
    constructor <;> linarith
  · right
    have := mul_le_mul_of_nonneg_left (sub_nonpos.mpr h) f0
    have := mul_le_mul_of_nonpos_right f1 (sub_nonpos.mpr h)
    constructor <;> linarith

theorem seg_capture (e : Bool) (r : NI) (a b : Knot) (l r' : RowKnot) (acc : NI × NI) (u : ℝ)
    (hu : mem r u) (ha : knotOK a l = true) (hb : knotOK b r' = true) (hs : segOK a l r' = true)
    (h1 : (l.x:ℝ) ≤ u) (h2 : u ≤ r'.x) :
    mem (stepAcc e r a b acc).1 (affineValue e u l r') ∧
    mem (stepAcc e r a b acc).2 (KMeansCentered.affineSlope e l r' : ℝ) := by
  have hq := Q_pos
  obtain ⟨ar, av⟩ := knotOK_mem ha e
  obtain ⟨br, bv⟩ := knotOK_mem hb e
  obtain ⟨sl, lt⟩ := segOK_mem hs e
  have ltr : (l.x:ℝ) < r'.x := by exact_mod_cast lt
  have hu' := hu; have ar' := ar; have br' := br
  unfold mem at hu' ar' br'; rw [lo_real, hi_real] at hu' ar' br'
  have m1 := mul_le_mul_of_nonneg_right h1 hq.le
  have m2 := mul_le_mul_of_nonneg_right h2 hq.le
  have t1 : Nat.blt (Nat.add a.r.L r.H) K2 = false := by
    apply blt_K2_false; linarith [hu'.2, ar'.1]
  have t2 : Nat.blt (Nat.add b.r.H r.L) K2 = false := by
    apply blt_K2_false; linarith [hu'.1, br'.2]
  have loc : mem (⟨nmin r.L a.r.L, nmin r.H b.r.H⟩ : NI) u := by
    unfold mem; rw [lo_real, hi_real]; simp only [nmin_eq]
    constructor
    · rcases le_total r.L a.r.L with h | h
      · rw [min_eq_left h]; exact hu'.1
      · rw [min_eq_right h]; linarith [ar'.1]
    · rcases le_total r.H b.r.H with h | h
      · rw [min_eq_left h]; exact hu'.2
      · rw [min_eq_right h]; linarith [br'.2]
  have val1 : mem ((a.val e).add ((a.slope e).mul ((⟨nmin r.L a.r.L, nmin r.H b.r.H⟩ : NI).sub a.r)))
      (affineValue e u l r') := by
    rw [affine_eq e l r' u ltr]; exact add_mem av (mul_mem sl (sub_mem loc ar))
  have val2 := hull_between av bv (affine_between e l r' u h1 h2 ltr)
  have res : stepAcc e r a b acc = (acc.1.hull (((a.val e).add ((a.slope e).mul
      ((⟨nmin r.L a.r.L, nmin r.H b.r.H⟩ : NI).sub a.r))).meet ((a.val e).hull (b.val e))),
      acc.2.hull (a.slope e)) := by
    unfold stepAcc; rw [t1, t2]; rfl
  rw [res]
  exact ⟨hull_right (meet_mem val1 val2), hull_right sl⟩

/-! ## Values -/

theorem walk_value (e : Bool) (r : NI) (u : ℝ) (hu : mem r u) :
    ∀ (rs : List RowKnot) (l : RowKnot) (ks : List Knot) (acc : NI × NI),
      corr ks l rs = true → (l.x:ℝ) ≤ u → u < (lastX l rs : ℝ) →
      mem (KReplay.walk e r ks acc).1 (KMeansBox.walk e u l rs) ∧ ∃ k, mem (KReplay.walk e r ks acc).2 k := by
  intro rs
  induction rs with
  | nil =>
    intro l ks acc _ h1 h2
    simp only [lastX] at h2; exact absurd h1 (not_le.mpr h2)
  | cons r' rs' ih =>
    intro l ks acc hc h1 h2
    match ks, hc with
    | a :: b :: rest, hc =>
      simp only [corr, Bool.and_eq_true] at hc
      obtain ⟨⟨ha, hs⟩, hc'⟩ := hc
      have hb : knotOK b r' = true := corr_head hc'
      rw [walk_cons]
      by_cases hlt : u < (r'.x:ℝ)
      · have cap := seg_capture e r a b l r' acc u hu ha hb hs h1 hlt.le
        have inc := walk_incl e r (b :: rest) (stepAcc e r a b acc)
        simp only [KMeansBox.walk, ite_eq_left hlt]
        exact ⟨incl_mem inc.1 cap.1, _, incl_mem inc.2 cap.2⟩
      · simp only [KMeansBox.walk, ite_eq_right hlt]
        exact ih r' (b :: rest) (stepAcc e r a b acc) hc' (le_of_not_gt hlt) (by simpa [lastX] using! h2)

theorem tail_false : KMeansFrozen.tail false = 5201657569612923/562949953421312 := by
  simp only [KMeansFrozen.tail, KMeansFrozen.Knot.val, KMeansFrozen.k19, Bool.false_eq_true, ite_false]
theorem tail_true : KMeansFrozen.tail true = 2118802887189463/70368744177664 := by
  simp only [KMeansFrozen.tail, KMeansFrozen.Knot.val, KMeansFrozen.k19, ite_true]

theorem tail_val_mem (e : Bool) : mem (lastKnot.val e) (KMeansFrozen.tail e) := by
  unfold mem; rw [lo_real, hi_real]
  cases e
  · simp only [Knot.val, Bool.false_eq_true, ite_false, lastKnot_v0, tail_false]
    have h : 158741991260 ≤ K := by norm_num [K]
    rw [Nat.cast_sub h]; push_cast
    constructor <;> norm_num [Q]
  · simp only [Knot.val, ite_true, lastKnot_v1, tail_true]
    have h : 517285861130 ≤ K := by norm_num [K]
    rw [Nat.cast_sub h]; push_cast
    constructor <;> norm_num [Q]

theorem table_walk (e : Bool) (u : ℝ) (h0 : 0 ≤ u) :
    tableValue e u KMeansFrozen.q0 KMeansFrozen.rows = KMeansBox.walk e u KMeansFrozen.q0 KMeansFrozen.rows := by
  obtain ⟨r1, rs, hr, hx⟩ := q1x
  unfold tableValue
  split_ifs with h
  · have q0r : ((KMeansFrozen.q0.x : ℚ) : ℝ) = 0 := by rw [q0x]; simp
    have u0 : u = 0 := le_antisymm (by rw [q0r] at h; exact h) h0
    rw [hr, KMeansBox.walk, u0, ite_eq_left (by exact_mod_cast hx)]
    simp [affineValue, q0r]
  · rfl

def startAcc (e : Bool) (r : NI) : NI × NI :=
  if Nat.blt (Nat.add lastKnot.r.L r.H) K2 then (emptyNI, emptyNI) else (lastKnot.val e, zero)

theorem multVS_eq (e : Bool) (A W : NI) :
    multVS e A W = KReplay.walk e (ratio A W) knots (startAcc e (ratio A W)) := rfl

theorem startAcc_tail (e : Bool) (r : NI) (h : (10:ℝ) * Q ≤ hi r) :
    startAcc e r = (lastKnot.val e, zero) := by
  have hq := Q_pos
  have tl : Nat.blt (Nat.add lastKnot.r.L r.H) K2 = false := by
    apply blt_K2_false; rw [lastKnot_r]
    have hK : 171798691840 ≤ K := by norm_num [K]
    rw [Nat.cast_sub hK]; push_cast
    have : (171798691840:ℝ) = 10 * Q := by norm_num [Q]
    rw [hi_real] at h; linarith
  unfold startAcc; rw [tl]; rfl

/-- The value enclosure of the multiplier table walk, with a member of the slope hull. -/
theorem multVS_value (e : Bool) (A W : NI) (ρ : ℝ) (hρ : mem (ratio A W) ρ) (h0 : 0 ≤ ρ) :
    mem (multVS e A W).1 (KMeansFrozen.multiplier e ρ) ∧ ∃ k, mem (multVS e A W).2 k := by
  have hq := Q_pos
  rw [multVS_eq]
  by_cases h10 : (10:ℝ) ≤ ρ
  · have hρ' := hρ; unfold mem at hρ'
    rw [startAcc_tail e (ratio A W) (by nlinarith [hρ'.2])]
    have inc := walk_incl e (ratio A W) knots (lastKnot.val e, zero)
    rw [KMeansFrozen.on_tail e ρ h10]
    exact ⟨incl_mem inc.1 (tail_val_mem e), 0, incl_mem inc.2 zero_mem⟩
  · push Not at h10
    rw [← KMeansFrozen.table_agrees, table_walk e ρ h0]
    apply walk_value e (ratio A W) ρ hρ _ _ knots _ corr_frozen
    · rw [q0x]; simpa using! h0
    · rw [lastX_frozen]; simpa using! h10

/-! ## Slopes -/

theorem walkSlope_proper (e : Bool) : ∀ (rs : List RowKnot) (B : KMeansBox.Box) (l : RowKnot),
    (KMeansCentered.walkSlope e B l rs).lo ≤ (KMeansCentered.walkSlope e B l rs).hi
  | [], B, l => by
    change (KMeansBox.Box.point ((0:ℕ):ℚ)).lo ≤ (KMeansBox.Box.point ((0:ℕ):ℚ)).hi
    exact le_rfl
  | r :: rs, B, l => by
    simp only [KMeansCentered.walkSlope]
    split_ifs
    · exact walkSlope_proper e rs B r
    · simp [KMeansBox.Box.point]
    · simp only [KMeansBox.hull, KMeansBox.Box.point]
      exact le_trans (min_le_left _ _) (le_max_left _ _)

theorem walkSlope_incl (e : Bool) (r : NI) : ∀ (rs : List RowKnot) (l : RowKnot) (ks : List Knot)
    (acc : NI × NI) (B : KMeansBox.Box),
    corr ks l rs = true → l.x ≤ B.lo → (lo r : ℝ) ≤ (B.lo : ℝ) * Q → (B.hi : ℝ) * Q ≤ hi r →
    B.lo ≤ B.hi → ((lastX l rs : ℝ) * Q ≤ hi r → mem acc.2 0) →
    ∀ k : ℝ, (KMeansCentered.walkSlope e B l rs).holds k → mem (KReplay.walk e r ks acc).2 k := by
  have hq := Q_pos
  intro rs
  induction rs with
  | nil =>
    intro l ks acc B hc hl hlo hhi hB ht k hk
    have hk0 : k = 0 := by
      change (((KMeansBox.Box.point ((0:ℕ):ℚ)).lo : ℝ) ≤ k ∧ k ≤ ((KMeansBox.Box.point ((0:ℕ):ℚ)).hi : ℝ)) at hk
      simp only [KMeansBox.Box.point, Nat.cast_zero, Rat.cast_zero] at hk
      linarith [hk.1, hk.2]
    subst hk0
    have hlr : (l.x:ℝ) ≤ B.lo := by exact_mod_cast hl
    have hBr : (B.lo:ℝ) ≤ B.hi := by exact_mod_cast hB
    have zero_in : mem acc.2 0 := ht (by simp only [lastX]; nlinarith)
    cases ks with
    | nil => simp [corr] at hc
    | cons a rest =>
      cases rest with
      | nil => rw [walk_one]; exact zero_in
      | cons b rest => simp [corr] at hc
  | cons r' rs' ih =>
    intro l ks acc B hc hl hlo hhi hB ht k hk
    match ks, hc with
    | a :: b :: rest, hc =>
      simp only [corr, Bool.and_eq_true] at hc
      obtain ⟨⟨ha, hs⟩, hc'⟩ := hc
      have hb : knotOK b r' = true := corr_head hc'
      rw [walk_cons]
      have inc := walk_incl e r (b :: rest) (stepAcc e r a b acc)
      have st := stepAcc_incl e r a b acc
      have ht' : (lastX r' rs' : ℝ) * Q ≤ hi r → mem (stepAcc e r a b acc).2 0 :=
        fun h => incl_mem st.2 (ht (by simpa [lastX] using! h))
      have hlr : (l.x:ℝ) ≤ B.lo := by exact_mod_cast hl
      have hBr : (B.lo:ℝ) ≤ B.hi := by exact_mod_cast hB
      obtain ⟨ar, _⟩ := knotOK_mem ha e
      obtain ⟨br, _⟩ := knotOK_mem hb e
      have ar' := ar; have br' := br
      unfold mem at ar' br'
      -- capture of the segment slope when B meets [l.x, r'.x]
      have capture (hlt : (B.lo:ℝ) < r'.x) :
          mem (KReplay.walk e r (b :: rest) (stepAcc e r a b acc)).2 (KMeansCentered.affineSlope e l r' : ℝ) := by
        have hu : mem r (B.lo:ℝ) := by
          unfold mem; constructor
          · exact hlo
          · nlinarith
        have cap := seg_capture e r a b l r' acc (B.lo:ℝ) hu ha hb hs hlr hlt.le
        exact incl_mem inc.2 cap.2
      simp only [KMeansCentered.walkSlope] at hk
      split_ifs at hk with c1 c2
      · exact ih r' (b :: rest) (stepAcc e r a b acc) B hc' c1 hlo hhi hB ht' k hk
      · have hlt : (B.lo:ℝ) < r'.x := by exact_mod_cast lt_of_not_ge c1
        have hk' : k = (KMeansCentered.affineSlope e l r' : ℝ) := by
          simp only [KMeansBox.Box.holds, KMeansBox.Box.point] at hk; linarith [hk.1, hk.2]
        rw [hk']; exact capture hlt
      · have hlt : (B.lo:ℝ) < r'.x := by exact_mod_cast lt_of_not_ge c1
        have hgt : (r'.x:ℝ) < B.hi := by exact_mod_cast lt_of_not_ge c2
        set W' := KMeansCentered.walkSlope e ⟨r'.x, B.hi⟩ r' rs'
        have sub := ih r' (b :: rest) (stepAcc e r a b acc) ⟨r'.x, B.hi⟩ hc' le_rfl
          (by simp only []; nlinarith) hhi (le_of_lt (by exact_mod_cast hgt)) ht'
        have pw := walkSlope_proper e rs' ⟨r'.x, B.hi⟩ r'
        have wl : mem (KReplay.walk e r (b :: rest) (stepAcc e r a b acc)).2 (W'.lo:ℝ) :=
          sub _ ⟨le_rfl, by exact_mod_cast pw⟩
        have wh : mem (KReplay.walk e r (b :: rest) (stepAcc e r a b acc)).2 (W'.hi:ℝ) :=
          sub _ ⟨by exact_mod_cast pw, le_rfl⟩
        have cs := capture hlt
        simp only [KMeansBox.Box.holds, KMeansBox.hull, KMeansBox.Box.point] at hk
        push_cast at hk
        obtain ⟨k1, k2⟩ := hk
        rcases min_choice (KMeansCentered.affineSlope e l r' : ℝ) (W'.lo:ℝ) with m | m <;>
          rcases max_choice (KMeansCentered.affineSlope e l r' : ℝ) (W'.hi:ℝ) with n | n <;>
          rw [m] at k1 <;> rw [n] at k2
        · exact mem_between cs cs k1 k2
        · exact mem_between cs wh k1 k2
        · exact mem_between wl cs k1 k2
        · exact mem_between wl wh k1 k2

theorem ratio_lo_nonneg (A W : NI) : (0:ℝ) ≤ lo (ratio A W) := by
  have h : ∀ v : ℕ, (0:ℝ) ≤ (K:ℝ) - ((Nat.sub K v : ℕ):ℝ) := fun v => by
    have : ((Nat.sub K v : ℕ):ℝ) ≤ K := by exact_mod_cast Nat.sub_le K v
    linarith
  rw [lo_real]; exact h _

theorem multVS_slope (e : Bool) (A W : NI) (ρ1 ρ2 : ℝ) (h1 : mem (ratio A W) ρ1) (h2 : mem (ratio A W) ρ2)
    (p1 : 0 ≤ ρ1) (p2 : 0 ≤ ρ2) :
    ∃ k, mem (multVS e A W).2 k ∧
      KMeansFrozen.multiplier e ρ1 - KMeansFrozen.multiplier e ρ2 = k * (ρ1 - ρ2) := by
  have hq := Q_pos
  set r := ratio A W
  have lo0 := ratio_lo_nonneg A W
  by_cases hpos : (hi r : ℝ) ≤ 0
  · have e1 : ρ1 = 0 := by unfold mem at h1; nlinarith [h1.2]
    have e2 : ρ2 = 0 := by unfold mem at h2; nlinarith [h2.2]
    obtain ⟨_, k, hk⟩ := multVS_value e A W ρ1 h1 p1
    exact ⟨k, hk, by rw [e1, e2]; ring⟩
  push Not at hpos
  let B : KMeansBox.Box := ⟨(lo r : ℚ) / Q, (hi r : ℚ) / Q⟩
  have hold (ρ : ℝ) (h : mem r ρ) : B.holds ρ := by
    unfold mem at h; simp only [KMeansBox.Box.holds, B]; push_cast
    constructor
    · rw [div_le_iff₀ hq]; exact h.1
    · rw [le_div_iff₀ hq]; exact h.2
  obtain ⟨k, hk, eq⟩ := KMeansCentered.frozen_secant e B (hold ρ1 h1) (hold ρ2 h2)
  refine ⟨k, ?_, eq⟩
  have Blo : (B.lo:ℝ) * Q = lo r := by simp only [B]; push_cast; field_simp
  have Bhi : (B.hi:ℝ) * Q = hi r := by simp only [B]; push_cast; field_simp
  have q0lo : KMeansFrozen.q0.x ≤ B.lo := by
    rw [q0x]; simp only [B]; apply div_nonneg _ (by norm_num [Q]); exact_mod_cast lo0
  have Bhi0 : ¬ B.hi ≤ KMeansFrozen.q0.x := by
    rw [q0x]; simp only [B, not_le]; apply div_pos _ (by norm_num [Q]); exact_mod_cast hpos
  simp only [KMeansCentered.frozenSlope, KMeansCentered.tableSlope, ite_eq_right Bhi0, ite_eq_left q0lo] at hk
  rw [multVS_eq]
  apply walkSlope_incl e r KMeansFrozen.rows KMeansFrozen.q0 knots _ B corr_frozen q0lo
    (by rw [Blo]) (by rw [Bhi]) ?_ ?_ k hk
  · have := hold ρ1 h1; exact_mod_cast le_trans this.1 this.2
  · intro h
    rw [lastX_frozen] at h
    rw [startAcc_tail e r (by simpa using! h)]
    exact zero_mem

end
end KReplay
