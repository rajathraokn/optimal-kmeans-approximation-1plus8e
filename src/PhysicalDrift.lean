import PhysicalCollision
import PhysicalBounds

/-! The no-forced-touch frozen-clock part of (19) as a theorem about
the concrete rational transition, with all marginal and collision errors
expressed in the round parameters. -/
namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

def frozenChange (A S : Finset (Copy F Δ)) (G : Graph F Δ) (Bth : ℚ)
    (price : F → ℝ) (g m B R : ℝ) (w : Sample F Δ) :=
  let a := 1+m+B*oldMass g S
  let before := physicalCap A (25*R) price
  let after := physicalCap (update A G Bth w) (25*R) price
  let core := shadowNext A S G Bth w price a
  frozenValue g m B after (fun i => price i.1) core-frozenValue g m B before (fun i => price i.1) S

theorem frozen_no_force [SamplingOrder F] (A S : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (good : admissible A G) (mass : Δ ≤ A.card) (live : S ⊆ A)
    (price : F → ℝ) (g m B R : ℝ) (hg : 0 ≤ g) (hm : 0 ≤ m ∧ m ≤ 8) (hb : 0 ≤ B ∧ B ≤ 4)
    (hr : 0 ≤ R) (nn : ∀ s, 0 ≤ price s) (unit : oldMass g S ≤ 1) (near : ∀ i ∈ S, price i.1 ≤ R)
    (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G clock.B) :
    let Q := relevantSet S A G (possible A G clock.B)
    let before := physicalCap A (25*R) price
    let H := 38*R
    let p : ℝ := clock.p
    let err := ((Δ:ℝ)^2*p^2 + p*(clock.φ:ℝ))/2
    let pair := (5/2:ℝ)*p^2
    KMeansHistory.expect (actionLaw A G clock good) (frozenChange A S G clock.B price g m B R) ≤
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
  let L := actionLaw A G clock good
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
  have prob := actual_action_moments A G clock good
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

#print axioms frozen_no_force
end
end KMeansPhysicalCopies
