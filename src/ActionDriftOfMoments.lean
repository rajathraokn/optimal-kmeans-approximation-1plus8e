import PhysicalConditionalDrift

/-! The action side of the squared-distance drift for any normalized finite
law satisfying the selected-action marginal and pair bounds. These proofs
generalize PhysicalForced, PhysicalDrift, PhysicalForcedExpectation,
PhysicalTimeAdvance and PhysicalConditionalDrift to an explicit law. -/
namespace KMeansPhysicalCopies.ActionDrift
open KMeansSquared KMeansRounding KMeansSupport
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

structure Sampler (A : Finset (Copy F Δ)) (G : Graph F Δ) (c : Clock Δ) where
  law : KMeansHistory.Law (Sample F Δ)
  moments :
    (∀ e ∈ possible A G c.B, c.p/2-(Δ:ℚ)^2*c.p^2/2 ≤ mean law.atoms (fun w => flag (e ∈ chosen A G c.B w)) ∧
      mean law.atoms (fun w => flag (e ∈ chosen A G c.B w)) ≤ c.p*(1+c.φ)/2) ∧
    ∀ e f, e ≠ f → mean law.atoms (fun w => flag (e ∈ chosen A G c.B w ∧ f ∈ chosen A G c.B w)) ≤ (5/2:ℚ)*c.p^2

theorem relevant_probability (A S : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (law : Sampler A G clock) (good : admissible A G) (live : S ⊆ A) (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G clock.B) :
    let L := (law.law).atoms
    mean L (fun w => flag (relevantSet S A G (chosen A G clock.B w)).Nonempty) ≤
      ((S.card*Δ:ℕ):ℚ)*clock.p := by
  let L := (law.law).atoms
  let Q := relevantSet S A G (possible A G clock.B)
  have valid : IsLaw L := ⟨(law.law).nonneg,(law.law).total⟩
  have charge w : flag (relevantSet S A G (chosen A G clock.B w)).Nonempty ≤
      ∑ e ∈ Q, flag (e ∈ chosen A G clock.B w) := by
    have nonneg e : 0 ≤ flag (e ∈ chosen A G clock.B w) := by unfold flag; split <;> norm_num
    by_cases h : (relevantSet S A G (chosen A G clock.B w)).Nonempty
    · obtain ⟨e,he⟩ := h
      obtain ⟨sel,rel⟩ := Finset.mem_filter.mp he
      have can : e ∈ Q := Finset.mem_filter.mpr ⟨chosen_possible A G clock.B w sel,rel⟩
      have weight := Finset.single_le_sum (fun e _ => nonneg e) can
      rw [show flag (e ∈ chosen A G clock.B w)=1 from ite_eq_left sel] at weight
      rw [show flag (relevantSet S A G (chosen A G clock.B w)).Nonempty=1 from ite_eq_left ⟨e,he⟩]; exact weight
    · rw [show flag (relevantSet S A G (chosen A G clock.B w)).Nonempty=0 from ite_eq_right h]; exact Finset.sum_nonneg fun e _ => nonneg e
  have cmp := mean_mono L valid charge
  rw [mean_sum] at cmp
  have up (e) (he : e ∈ Q) := ((law.moments).1 e (Finset.mem_filter.mp he).1).2
  have total := Finset.sum_le_sum up
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  have count : (Q.card:ℚ) ≤ ((S.card*Δ:ℕ):ℚ) := by exact_mod_cast relevant_count A S G clock.B live good clear
  have rate : clock.p*(1+clock.φ)/2 ≤ clock.p := by
    linarith only [mul_le_mul_of_nonneg_left clock.boost.2 clock.nonnegative]
  exact cmp.trans (total.trans (mul_le_mul count rate (by nlinarith only [clock.nonnegative,mul_nonneg clock.nonnegative clock.boost.1]) (Nat.cast_nonneg _)))

theorem frozen_no_force (A S : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (law : Sampler A G clock) (good : admissible A G) (mass : Δ ≤ A.card) (live : S ⊆ A)
    (price : F → ℝ) (g m B R : ℝ) (hg : 0 ≤ g) (hm : 0 ≤ m ∧ m ≤ 8) (hb : 0 ≤ B ∧ B ≤ 4)
    (hr : 0 ≤ R) (nn : ∀ s, 0 ≤ price s) (unit : oldMass g S ≤ 1) (near : ∀ i ∈ S, price i.1 ≤ R)
    (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G clock.B) :
    let Q := relevantSet S A G (possible A G clock.B)
    let before := physicalCap A (25*R) price
    let H := 38*R
    let p : ℝ := clock.p
    let err := ((Δ:ℝ)^2*p^2 + p*(clock.φ:ℝ))/2
    let pair := (5/2:ℝ)*p^2
    KMeansHistory.expect (law.law) (frozenChange A S G clock.B price g m B R) ≤
      p/2*(∑ e ∈ Q, actionScore A S G price g m B before e) +
      H*(S.card*Δ:ℕ)*err + (3/2:ℝ)*H*((S.card*Δ:ℕ):ℝ)^2*pair := by
  let Q := relevantSet S A G (possible A G clock.B)
  let c := fun (i : Copy F Δ) => price i.1
  let a := 1+m+B*oldMass g S
  let before := physicalCap A (25*R) price
  let H := 38*R
  let p : ℝ := clock.p
  let err := ((Δ:ℝ)^2*p^2 + p*(clock.φ:ℝ))/2
  let pair := (5/2:ℝ)*p^2
  let L := law.law
  let selected := fun w => relevantSet S A G (chosen A G clock.B w)
  let event := fun e (w : Sample F Δ) => e ∈ chosen A G clock.B w
  have pn : 0≤p := by dsimp only [p]; exact_mod_cast clock.nonnegative
  have φn : 0≤(clock.φ:ℝ) := by exact_mod_cast clock.boost.1
  have en : 0≤err := by dsimp [err]; positivity
  have pairn : 0≤pair := by dsimp [pair]; positivity
  have hn : 0 ≤ H := by dsimp only [H]; positivity
  have cap := cap_range A (25*R) price (by positivity) nn
  have prices (i) (hi : i ∈ S) : 0 ≤ c i ∧ c i ≤ R := ⟨nn i.1,near i hi⟩
  have sub (w) : selected w ⊆ Q := by
    intro e he
    obtain ⟨chosenE,relev⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨chosen_possible A G clock.B w chosenE,relev⟩
  have eq (e) (he : e ∈ Q) (w) : e ∈ selected w ↔ event e w := by
    exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h => Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp he).2⟩⟩
  have prob := law.moments
  have marg (e) (he : e ∈ Q) : |(mean L.atoms (fun w => flag (event e w)):ℝ)-p/2| ≤ err := by
    obtain ⟨lo,hi⟩ := prob.1 e (Finset.mem_filter.mp he).1
    have low : p/2-(Δ:ℝ)^2*p^2/2 ≤ (mean L.atoms (fun w => flag (event e w)):ℝ) := by dsimp only [p,L,event]; exact_mod_cast lo
    have high : (mean L.atoms (fun w => flag (event e w)):ℝ) ≤ p*(1+(clock.φ:ℝ))/2 := by dsimp only [p,L,event]; exact_mod_cast hi
    rw [abs_le]
    dsimp only [err]
    constructor <;> linarith only [low,high,mul_nonneg pn φn,mul_nonneg (sq_nonneg (Δ:ℝ)) (sq_nonneg p)]
  have joint (e f) (ne : e ≠ f) : (mean L.atoms (fun w => flag (event e w ∧ event f w)):ℝ) ≤ pair := by
    have cast : (mean L.atoms (fun w => flag (event e w ∧ event f w)):ℝ) ≤ (((5/2:ℚ)*clock.p^2:ℚ):ℝ) :=
      (Rat.cast_le (K:=ℝ)).mpr (prob.2 e f ne)
    push_cast at cast
    exact cast
  let score := actionScore A S G price g m B before
  let change := frozenChange A S G clock.B price g m B R
  have scores (e) (_ : e ∈ Q) : |score e| ≤ H := score_bound A S G e price g m B R before hg hm hb hr nn unit near cap
  have cases' (w) := frozen_batch_cases A S G clock.B w price g m B (25*R) hg hb.1 unit
    (fun i _ => nn i.1) clock.positive mass live good clear
  have up (w) : change w ≤ H := by
    let K := shadowNext A S G clock.B w price a
    have within : K ⊆ S := by
      intro i hi
      have kept := shadow_sub_remain A S G clock.B w price a hi
      exact ((mem_old ..).mp kept).1.1
    have pre := (potential_range S g m B R before c hg hm hb hr unit prices cap).1
    have post := (potential_range K g m B R (physicalCap (update A G clock.B w) (25*R) price) c
      hg hm hb hr ((mass_mono _ hg within).trans unit) (fun i hi => prices i (within hi))
      (cap_range _ _ _ (by positivity) nn)).2
    exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg post pre)
  have cmp := law_collisions L Q selected event sub eq change score (p/2) err pair H hn pairn up scores
    (fun w => (cases' w).1) (fun w => (cases' w).2) marg joint
  have count : (Q.card:ℝ) ≤ ((S.card*Δ:ℕ):ℝ) := by exact_mod_cast relevant_count A S G clock.B live good clear
  have loss := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left count hn) en
  have two := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Q.card) count 2)
    (show 0≤(3/2:ℝ)*H by positivity)) pairn
  exact cmp.trans (add_le_add (add_le_add_right loss _) two)

theorem frozen_forced (A S : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (law : Sampler A G clock) (good : admissible A G) (mass : Δ ≤ A.card) (live : S ⊆ A)
    (price : F → ℝ) (g m Bmin B R : ℝ) (hg : 0 < g) (hm : 0 ≤ m ∧ m ≤ 8)
    (pos : 0 < Bmin) (hb : Bmin ≤ B ∧ B ≤ 4) (hr : 0 ≤ R) (nn : ∀ s, 0 ≤ price s)
    (unit : oldMass g S ≤ 1) (touch : (forcedPart A S G clock.B).Nonempty) :
    let c := fun (i : Copy F Δ) => price i.1
    let a := 1+m+B*oldMass g S
    let b := physicalCap A R price
    let Q := oldCost g c S+(1-oldMass g S)*b
    let κ := min 1 (Bmin*g/(1+1/g))
    let post := fun w => frozenValue g m B (physicalCap (update A G clock.B w) R price) c
      (batchShadow A S G clock.B w price a)
    KMeansHistory.expect (law.law) post - frozenValue g m B b c S ≤
      ((13+1/g)*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ)-κ)*Q := by
  let c := fun (i : Copy F Δ) => price i.1
  let a := 1+m+B*oldMass g S
  let b := physicalCap A R price
  let Q := oldCost g c S+(1-oldMass g S)*b
  let κ := min 1 (Bmin*g/(1+1/g))
  let rem := S \ forcedPart A S G clock.B
  let mid := physicalCap (forcedActive A G clock.B) R price
  let midF := frozenValue g m B mid c rem
  let K := fun w => batchShadow A S G clock.B w price a
  let cap := fun w => physicalCap (update A G clock.B w) R price
  let post := fun w => frozenValue g m B (cap w) c (K w)
  let L := law.law
  let seen := fun w => (relevantSet rem A G (chosen A G clock.B w)).Nonempty
  have remSub : rem ⊆ S := Finset.sdiff_subset
  have yrem := (mass_mono _ hg.le remSub).trans unit
  have clear := residual_clear A S G clock.B
  have cell (i : Copy F Δ) : 0 ≤ g*c i := mul_nonneg hg.le (nn i.1)
  have V0 : 0 ≤ oldCost g c S := Finset.sum_nonneg fun i _ => cell i
  have b0 : 0 ≤ b := (cap_range A R price hr nn).1
  have qv : oldCost g c S ≤ Q := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr unit) b0)
  have Q0 := V0.trans qv
  have H0 : 0 ≤ (13+1/g)*Q := by positivity
  obtain ⟨_,drop,mCap⟩ := forced_drop A S G clock good mass price g m Bmin B R hg hm.1 pos hb.1 hr nn unit touch
  change κ*Q ≤ frozenValue g m B b c S-midF at drop
  change mid ≤ oldCost g c S/g at mCap
  have m0 : 0 ≤ mid := (cap_range _ R price hr nn).1
  have coef := coefficient_range rem g m B hg.le hm ⟨pos.le.trans hb.1,hb.2⟩ yrem
  have midF0 : 0 ≤ midF := add_nonneg (mul_nonneg coef.1 (Finset.sum_nonneg fun i _ => cell i))
    (mul_nonneg (sub_nonneg.mpr yrem) m0)
  have per (w : Sample F Δ) : post w ≤ midF+((13+1/g)*Q)*(flag (seen w):ℝ) := by
    have capM : cap w ≤ mid := (forced_caps A G clock.B w R price clock.positive mass good).1
    by_cases occ : seen w
    · have kk : K w ⊆ S := by
        intro i hi
        have hp := shadow_sub_remain A rem G clock.B w price a hi
        exact remSub ((mem_old ..).mp hp).1.1
      have ky : oldMass g (K w) ≤ 1 := (mass_mono _ hg.le kk).trans unit
      have kn : 0 ≤ oldMass g (K w) := mul_nonneg hg.le (Nat.cast_nonneg _)
      have vc : oldCost g c (K w) ≤ oldCost g c S :=
        Finset.sum_le_sum_of_subset_of_nonneg kk (fun i _ _ => cell i)
      have coeff := coefficient_range (K w) g m B hg.le hm ⟨pos.le.trans hb.1,hb.2⟩ ky
      have c0 := (cap_range (update A G clock.B w) R price hr nn).1
      have one := mul_le_mul coeff.2 vc (Finset.sum_nonneg (fun i _ => cell i)) (by norm_num)
      have two := mul_le_mul (show 1-oldMass g (K w)≤1 by linarith) (capM.trans mCap) c0 (by norm_num)
      change frozenValue g m B (cap w) c (K w) ≤ _
      unfold frozenValue potential
      rw [show flag (seen w)=1 from ite_eq_left occ]
      simp only [Rat.cast_one,mul_one]
      rw [div_eq_mul_inv] at two
      rw [one_div]
      calc
        _ ≤ 13*oldCost g c S+1*(oldCost g c S*g⁻¹) := add_le_add one two
        _ = (13+g⁻¹)*oldCost g c S := by ring
        _ ≤ (13+g⁻¹)*Q := mul_le_mul_of_nonneg_left qv (by positivity)
        _ ≤ _ := le_add_of_nonneg_left midF0
    · have still : K w=rem := shadow_empty A rem G clock.B w price a (remSub.trans live)
        (fun i hi => (good i hi).2) clear (Finset.not_nonempty_iff_eq_empty.mp occ)
      change frozenValue g m B (cap w) c (K w) ≤ _
      rw [still,show flag (seen w)=0 from ite_eq_right occ]
      simp only [Rat.cast_zero,mul_zero,add_zero]
      exact add_le_add_right (mul_le_mul_of_nonneg_left capM (sub_nonneg.mpr yrem)) _
  have cmp := KMeansHistory.exp_mono L post (fun w => midF+((13+1/g)*Q)*(flag (seen w):ℝ)) (fun e _ => per e.2)
  rw [KMeansHistory.exp_add,KMeansHistory.exp_const,KMeansHistory.exp_mul] at cmp
  have valid : IsLaw L.atoms := ⟨L.nonneg,L.total⟩
  have realFlag := cast_mean L.atoms valid (fun w => flag (seen w))
  change KMeansHistory.expect L (fun w => (flag (seen w):ℝ)) = _ at realFlag
  rw [realFlag] at cmp
  have rawProb := ActionDrift.relevant_probability A rem G clock law good (remSub.trans live) clear
  have prob : (mean L.atoms (fun w => flag (seen w)):ℝ) ≤ ((rem.card*Δ:ℕ):ℝ)*(clock.p:ℝ) := by
    have rat : mean L.atoms (fun w => flag (seen w)) ≤ ((rem.card*Δ:ℕ):ℚ)*clock.p := rawProb
    exact_mod_cast rat
  have card : ((rem.card*Δ:ℕ):ℝ) ≤ ((S.card*Δ:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_right Δ (Finset.card_le_card remSub)
  have p0 : 0 ≤ (clock.p:ℝ) := by exact_mod_cast clock.nonnegative
  have risk := prob.trans (mul_le_mul_of_nonneg_right card p0)
  change KMeansHistory.expect L post-frozenValue g m B b c S ≤
    ((13+1/g)*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ)-κ)*Q
  have avg := cmp.trans (add_le_add_right (mul_le_mul_of_nonneg_left risk H0) midF)
  have rearr : ((13+1/g)*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ)-κ)*Q =
      ((13+1/g)*Q)*(((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ))-κ*Q := by ring
  rw [rearr]
  calc
    _ ≤ _ := sub_le_sub avg (le_sub_iff_add_le.mp drop)
    _ = _ := by ring

theorem clock_no_force (A S : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (law : Sampler A G clock) (good : admissible A G) (live : S ⊆ A) (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G clock.B)
    (price : F → ℝ) (g a radius t η H : ℝ) (hg : 0 ≤ g) (nn : ∀ s, 0 ≤ price s)
    (unit : oldMass g S ≤ 1) (ht : 0 ≤ t) (hor : t+(clock.ℓ:ℝ) ≤ H) (hη : 0 < η)
    (hℓ : 0 < (clock.ℓ:ℝ)) (tick : (clock.ℓ:ℝ) < tickLimit H η hη) :
    let c := fun (i : Copy F Δ) => price i.1
    let V := oldCost g c S
    let ℓ := (clock.ℓ:ℝ)
    let K := fun w => shadowNext A S G clock.B w price a
    let cap := fun w => physicalCap (update A G clock.B w) radius price
    KMeansHistory.expect (law.law) (fun w => clockValue (t+ℓ) g (cap w) c (K w)-clockValue t g (cap w) c (K w))
      ≤ ℓ*(clockSlope t (oldMass g S)*V)+η*ℓ*V+32*ℓ*V*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ) := by
  let ℓ := (clock.ℓ:ℝ)
  let c := fun (i : Copy F Δ) => price i.1
  let V := oldCost g c S
  let cap := fun w => physicalCap (update A G clock.B w) radius price
  let K := fun w => shadowNext A S G clock.B w price a
  let move := fun w => clockValue (t+ℓ) g (cap w) c (K w)-clockValue t g (cap w) c (K w)
  let L := law.law
  let seen := fun w => (relevantSet S A G (chosen A G clock.B w)).Nonempty
  have V0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg hg (nn i.1)
  have y0 : 0 ≤ oldMass g S := mul_nonneg hg (Nat.cast_nonneg _)
  let base := ℓ*(clockSlope t (oldMass g S)*V)+η*ℓ*V
  have per (w : Sample F Δ) : move w ≤ base+32*ℓ*V*(flag (seen w):ℝ) := by
    by_cases occ : seen w
    · have kk : K w ⊆ S := by
        intro i hi; exact ((mem_old ..).mp (shadow_sub_remain A S G clock.B w price a hi)).1.1
      have coarse := clock_movement_coarse (K w) S kk c g (cap w) t ℓ η H hg (fun i _ => nn i.1) unit ht hor hη hℓ tick
      have der := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (abs_le.mp (slope_bound t _ ht ⟨y0,unit⟩)).1 V0) hℓ.le
      rw [show flag (seen w)=1 from ite_eq_left occ]
      simp only [Rat.cast_one,mul_one]
      dsimp only [base]
      apply coarse.trans
      change (16+η)*ℓ*V ≤ _
      linarith only [der]
    · have still : K w=S := shadow_empty A S G clock.B w price a live
        (fun i hi => (good i hi).2) clear (Finset.not_nonempty_iff_eq_empty.mp occ)
      rw [show flag (seen w)=0 from ite_eq_right occ]
      simp only [Rat.cast_zero,mul_zero,add_zero]
      dsimp only [move]; rw [still]
      exact clock_movement S c g (cap w) t ℓ η H hg (fun i _ => nn i.1) unit ht hor hη hℓ tick
  have cmp := KMeansHistory.exp_mono L move (fun w => base+32*ℓ*V*(flag (seen w):ℝ)) (fun e _ => per e.2)
  rw [KMeansHistory.exp_add,KMeansHistory.exp_const,KMeansHistory.exp_mul] at cmp
  have valid : KMeansSupport.IsLaw L.atoms := ⟨L.nonneg,L.total⟩
  have ev := cast_mean L.atoms valid (fun w => flag (seen w))
  change KMeansHistory.expect L (fun w => (flag (seen w):ℝ)) = _ at ev
  rw [ev] at cmp
  have rat := ActionDrift.relevant_probability A S G clock law good live clear
  have prob : (KMeansSupport.mean L.atoms (fun w => flag (seen w)):ℝ) ≤ ((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ) := by
    exact_mod_cast (show KMeansSupport.mean L.atoms (fun w => flag (seen w)) ≤ ((S.card*Δ:ℕ):ℚ)*clock.p from rat)
  have scale := mul_le_mul_of_nonneg_left prob (show 0≤32*ℓ*V by positivity)
  change KMeansHistory.expect L move ≤ base+32*ℓ*V*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ)
  exact cmp.trans (add_le_add_right (scale.trans_eq (by ring)) base)

theorem conditional_drift (A S : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (law : Sampler A G clock) (good : admissible A G) (mass : Δ ≤ A.card) (live : S ⊆ A)
    (price : F → ℝ) (g R t η H : ℝ) (hg : 0 < g) (scale : g*(Δ:ℝ)=1)
    (hr : 0 ≤ R) (nn : ∀ s, 0 ≤ price s) (unit : oldMass g S ≤ 1) (near : ∀ i ∈ S, price i.1 ≤ R)
    (ht : 0 ≤ t) (hor : t+(clock.ℓ:ℝ) ≤ H) (hη : 0 < η) (hℓ : 0 < (clock.ℓ:ℝ))
    (tick : (clock.ℓ:ℝ) < tickLimit H η hη)
    (small : (13+1/g)*((S.card*Δ:ℕ):ℝ)*(clock.p:ℝ) + (62+η)*(clock.ℓ:ℝ) ≤
      min 1 ((4*Real.exp (-1))*g/(1+1/g))) :
    let ℓ := (clock.ℓ:ℝ)
    let p := (clock.p:ℝ)
    let c := fun (i : Copy F Δ) => price i.1
    let V := oldCost g c S
    let b := physicalCap A (25*R) price
    let B := KMeansClock.B (xclock t)
    let m := clockM t
    let K := fun w => batchShadow A S G clock.B w price (clockCoef t (oldMass g S))
    let cap := fun w => physicalCap (update A G clock.B w) (25*R) price
    KMeansHistory.expect (law.law) (fun w => clockValue (t+ℓ) g (cap w) c (K w)) -
      clockValue t g b c S ≤
      ℓ*(clockSlope t (oldMass g S)*V+fullGenerator A S G price g m B b) +
      (η*ℓ*V+32*ℓ*V*((S.card*Δ:ℕ):ℝ)*p)+collisionAllowance Δ (S.card*Δ) p (clock.φ:ℝ) R := by
  let ℓ := (clock.ℓ:ℝ)
  let p := (clock.p:ℝ)
  let n : ℝ := ((S.card*Δ:ℕ):ℝ)
  let c := fun (i : Copy F Δ) => price i.1
  let V := oldCost g c S
  let y := oldMass g S
  let b := physicalCap A (25*R) price
  let B := KMeansClock.B (xclock t)
  let m := clockM t
  let a := 1+m+B*y
  let κ := min 1 ((4*Real.exp (-1))*g/(1+1/g))
  let gen := fullGenerator A S G price g m B b
  let Q := V+(1-y)*b
  let D := clockSlope t y*V
  let fee := η*ℓ*V+32*ℓ*V*n*p
  let Hc := collisionAllowance Δ (S.card*Δ) p (clock.φ:ℝ) R
  let L := law.law
  let K := fun w => batchShadow A S G clock.B w price a
  let cap := fun w => physicalCap (update A G clock.B w) (25*R) price
  let pre := clockValue t g b c S
  let mid := fun w => clockValue t g (cap w) c (K w)
  let post := fun w => clockValue (t+ℓ) g (cap w) c (K w)
  rw [clock_formula]
  change KMeansHistory.expect L post - pre ≤ ℓ*(D+gen)+fee+Hc
  change 0 < ℓ at hℓ
  have p0 : 0 ≤ p := by dsimp only [p]; exact_mod_cast clock.nonnegative
  have φ0 : 0 ≤ (clock.φ:ℝ) := by exact_mod_cast clock.boost.1
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have y0 : 0 ≤ y := mul_nonneg hg.le (Nat.cast_nonneg _)
  have V0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg hg.le (nn i.1)
  have b0 := (cap_range A (25*R) price (by positivity) nn).1
  change 0 ≤ b at b0
  have vq : V ≤ Q := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr unit) b0)
  have Q0 := V0.trans vq
  have fee0 : 0 ≤ fee := by dsimp only [fee]; positivity
  have Hc0 : 0 ≤ Hc := by dsimp only [Hc,collisionAllowance]; positivity
  have ⟨m0,m8,bmin,b4⟩ := clock_ranges t ht
  have mrange : 0 ≤ m ∧ m ≤ 8 := ⟨m0,m8⟩
  have brange : 0 ≤ B ∧ B ≤ 4 := ⟨le_trans (by positivity) bmin,b4⟩
  have preF : pre = frozenValue g m B b c S := clock_frozen ..
  have midF (w) : mid w = frozenValue g m B (cap w) c (K w) := clock_frozen ..
  have add := expect_shift L post mid
  have means : KMeansHistory.expect L post-pre = KMeansHistory.expect L (fun w => post w-mid w)+
      (KMeansHistory.expect L mid-pre) := by linarith only [add]
  rw [means]
  rcases (forcedPart A S G clock.B).eq_empty_or_nonempty with empty | touch
  · have clear (i) (hi : i ∈ S) : i.1 ∉ forcedSites A G clock.B := by
      intro h
      have hold : i ∈ forcedPart A S G clock.B := Finset.mem_filter.mpr ⟨hi,h⟩
      simp only [empty,Finset.notMem_empty] at hold
    have marked (w) : K w = shadowNext A S G clock.B w price a := batch_clear _ _ _ _ _ _ _ clear
    have time : KMeansHistory.expect L (fun w => post w-mid w) ≤ ℓ*D+fee := by
      have move := ActionDrift.clock_no_force A S G clock law good live clear price g a (25*R) t η H hg.le nn unit ht hor hη hℓ tick
      dsimp only [post,mid]; simp_rw [marked]
      exact move.trans_eq (add_assoc ..)
    have same (w) : mid w-pre = frozenChange A S G clock.B price g m B R w := by
      rw [midF,preF,marked]; rfl
    have paid := ActionDrift.frozen_no_force A S G clock law good mass live price g m B R hg.le mrange brange hr nn unit near clear
    let score := actionScore A S G price g m B b
    let scoreSum := ∑ e ∈ relevantSet S A G (possible A G clock.B), score e
    let full := ∑ h ∈ A, score (h,none)
    have fullBd : scoreSum ≤ full := sum_scores_le_full A S G clock.B price g m B b hg.le brange.1 nn clear
    have coeff : p/2 = ℓ*g := by
      have rat : p*(Δ:ℝ)=2*ℓ := by dsimp only [p,ℓ]; exact_mod_cast clock.rate
      linarith only [congrArg (g*·) rat,congrArg (p*·) scale]
    have genEq : gen=g*full := (Finset.mul_sum A (fun h => score (h,none)) g).symm
    have before : KMeansHistory.expect L mid-pre ≤ ℓ*gen+Hc := by
      rw [expect_offset]; simp_rw [same]
      have paid' : KMeansHistory.expect L (frozenChange A S G clock.B price g m B R) ≤ p/2*scoreSum + Hc := by
        exact paid.trans_eq (add_assoc ..)
      apply paid'.trans
      rw [coeff,genEq,mul_assoc]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fullBd hg.le) hℓ.le) _
    linarith only [time,before]
  · have frozen := ActionDrift.frozen_forced A S G clock law good mass live price g m (4*Real.exp (-1)) B (25*R) hg mrange
      (by positivity) ⟨bmin,b4⟩ (by positivity) nn unit touch
    have before : KMeansHistory.expect L mid-pre ≤ ((13+1/g)*n*p-κ)*Q := by
      rw [funext midF,preF]
      exact frozen
    have coarse : KMeansHistory.expect L (fun w => post w-mid w) ≤ (16+η)*ℓ*V := by
      apply (KMeansHistory.exp_mono L _ (fun _ => (16+η)*ℓ*V) ?_).trans_eq (KMeansHistory.exp_const ..)
      intro w _
      have kk : K w.2 ⊆ S := by
        intro i hi; exact ((mem_old ..).mp (batch_lineage A S G clock.B w.2 price a hi)).1.1
      exact clock_movement_coarse (K w.2) S kk c g (cap w.2) t ℓ η H hg.le (fun i _ => nn i.1) unit ht hor hη hℓ tick
    have genLow : -(30*Q) ≤ gen := generator_lower A S G price g m B b hg.le mrange brange b0 nn live unit
      (fun i hi => (good i hi).1) scale
    have dLow : -(16*Q) ≤ D := by
      have h := mul_le_mul_of_nonneg_right (abs_le.mp (slope_bound t y ht ⟨y0,unit⟩)).1 V0
      change -(16*Q) ≤ clockSlope t y*V
      linarith only [h,vq]
    change (13+1/g)*n*p+(62+η)*ℓ ≤ κ at small
    have budget := mul_le_mul_of_nonneg_right small Q0
    have vtime := mul_le_mul_of_nonneg_left vq (show 0≤(16+η)*ℓ by positivity)
    have lowD := mul_le_mul_of_nonneg_left (add_le_add dLow genLow) hℓ.le
    have absorb : (16+η)*ℓ*Q+((13+1/g)*n*p-κ)*Q ≤ ℓ*(-(16*Q) + -(30*Q)) := by
      calc
        _ = (((13+1/g)*n*p+(62+η)*ℓ)*Q-κ*Q)+ℓ*(-(16*Q) + -(30*Q)) := by ring
        _ ≤ _ := add_le_of_nonpos_left (sub_nonpos.mpr budget)
    exact (add_le_add (coarse.trans vtime) before).trans
      ((absorb.trans lowD).trans ((le_add_of_nonneg_right fee0).trans (le_add_of_nonneg_right Hc0)))

#print axioms conditional_drift
end
end KMeansPhysicalCopies.ActionDrift
