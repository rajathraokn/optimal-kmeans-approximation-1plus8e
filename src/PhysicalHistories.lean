import OrderedSampling
import FiniteHistory

/-! A rational law on finite histories of actual physical states. Each site
has Δ slots, each initial identity is recorded separately from reset slots,
and clients share the same graph/trigger law. -/
namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding
open scoped BigOperators Classical
noncomputable section
universe u v
variable {F : Type u} {C : Type v} {Δ : ℕ}

def asHistory {S : Type*} (L : Law S) (ok : IsLaw L) : KMeansHistory.Law S :=
  ⟨L,ok.1,ok.2⟩

theorem cast_mean {T : Type*} (L : Law T) (ok : IsLaw L) (f : T → ℚ) :
    KMeansHistory.expect (asHistory L ok) (fun s => (f s : ℝ)) = (mean L f : ℝ) := by
  dsimp only [KMeansHistory.expect,KMeansHistory.expList,asHistory,mean]
  push_cast
  simp [List.map_map,Function.comp_def]

variable [SamplingOrder F]

def graphLaw (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ) : Law (Graph F Δ) :=
  (orderedGraph S.active geom clock S.mass).val

theorem graphOK (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ) :
    IsLaw (graphLaw S geom clock) ∧ ∀ a ∈ graphLaw S geom clock, admissible S.active a.2 := by
  have cert := orderedGraph_spec S.active geom clock S.mass
  exact ⟨cert.1,fun a ha => (cert.2.2.1 a ha).2.1⟩

def advance (S : State F C Δ) (G : Graph F Δ) (good : admissible S.active G) (B : ℚ)
    (w : Sample F Δ) : State F C Δ where
  active := update S.active G B w
  old := fun c => remain S.active (S.old c) G B w
  mass := (transition_valid S.active ∅ G B w S.mass (Finset.empty_subset _) good).1
  lineage := fun c => (transition_valid S.active (S.old c) G B w S.mass (S.lineage c) good).2.1

/-- The fair mixture of the two proposal laws computed by pivot compression. -/
def actionLaw (A : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (_good : admissible A G) : KMeansHistory.Law (Sample F Δ) :=
  let z := orderedBranches A G clock
  asHistory (mixBranches z.val.1 z.val.2) (mix_valid _ _ z.property.1 z.property.2.1)

theorem action_survives (S : State F C Δ) (G : Graph F Δ) (clock : Clock Δ)
    (good : admissible S.active G) (c : C) :
    KMeansHistory.expect (actionLaw S.active G clock good)
      (fun w => ((advance S G good clock.B w).old c).card) ≤
      (1-(clock.ℓ:ℝ)/2)*((S.old c).card:ℝ) := by
  let z := orderedBranches S.active G clock
  let L := mixBranches z.val.1 z.val.2
  have vL : IsLaw L := mix_valid _ _ z.property.1 z.property.2.1
  have ps := survival_of_proposal_moments S.active G clock.B clock.p clock.φ clock.ℓ
    clock.positive clock.nonnegative clock.boost.1 clock.boost.2 clock.rate clock.tick clock.small
    (fun i hi => (good i hi).1) z.val.1 z.val.2 z.property.1 z.property.2.1
    z.property.2.2.2.2.1 z.property.2.2.2.2.2 (S.old c) (S.lineage c)
  let kept := fun w => remain S.active (S.old c) G clock.B w
  have card (w) : ((kept w).card : ℚ)=∑ i ∈ S.old c, flag (i ∈ kept w) := by
    have sub : kept w ⊆ S.old c := fun _ h => ((mem_old ..).mp h).1.1
    have eq : (S.old c).filter (· ∈ kept w) = kept w :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr sub)
    have ident := Finset.card_filter (fun i => i ∈ kept w) (S.old c)
    rw [eq] at ident
    have casted := congrArg (fun n : ℕ => (n:ℚ)) ident
    simp only [Nat.cast_sum,apply_ite,Nat.cast_one,Nat.cast_zero] at casted
    calc
      _ = _ := casted
      _ = _ := Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ kept w <;> simp [h,flag]
  have h : mean L (fun w => ((kept w).card : ℚ)) ≤ (1-clock.ℓ/2)*((S.old c).card:ℚ) := by
    simp_rw [card]
    rw [mean_sum]
    calc
      _ ≤ ∑ _i ∈ S.old c, (1-clock.ℓ/2) := Finset.sum_le_sum ps
      _ = _ := by simp; ring
  have coerced := cast_mean L vL (fun w => ((kept w).card : ℚ))
  simp only [Rat.cast_natCast] at coerced
  change KMeansHistory.expect (asHistory L vL) (fun w => ((kept w).card:ℝ)) ≤ _
  rw [coerced]
  exact_mod_cast h

/-- Invalid graphs have zero support in graphLaw. The identity fallback
makes the transition total on all graphs. -/
def branchStep (S : State F C Δ) (G : Graph F Δ) (clock : Clock Δ) : KMeansHistory.Law (State F C Δ) :=
  if h : admissible S.active G then
    KMeansHistory.bind (actionLaw S.active G clock h) (fun w => KMeansHistory.start (advance S G h clock.B w))
  else KMeansHistory.start S

def step (geom : Geometry F) (clock : Clock Δ) (S : State F C Δ) : KMeansHistory.Law (State F C Δ) :=
  KMeansHistory.bind (asHistory (graphLaw S geom clock) (graphOK S geom clock).1)
    (fun G => branchStep S G clock)

private theorem at_start {T : Type*} (s : T) (f : T → ℝ) :
    KMeansHistory.expect (KMeansHistory.start s) f = f s := by
  simp [KMeansHistory.expect,KMeansHistory.expList,KMeansHistory.start]

/-- The probability and state invariants in (29) now concern the actual
post-round copy sets under the rational finite physical graph/trigger law. -/
theorem one_step_survival (geom : Geometry F) (clock : Clock Δ) (S : State F C Δ) (c : C) :
    KMeansHistory.expect (step geom clock S) (fun T => ((T.old c).card : ℝ)) ≤
      (1-(clock.ℓ:ℝ)/2)*((S.old c).card:ℝ) := by
  rw [step,KMeansHistory.tower]
  calc
    _ ≤ KMeansHistory.expect (asHistory (graphLaw S geom clock) (graphOK S geom clock).1)
      (fun _ => (1-(clock.ℓ:ℝ)/2)*((S.old c).card:ℝ)) := by
      apply KMeansHistory.exp_mono
      intro a ha
      have valid := (graphOK S geom clock).2 a ha
      rw [branchStep,dif_pos valid,KMeansHistory.tower]
      simp_rw [at_start]
      exact action_survives S a.2 clock valid c
    _ = _ := KMeansHistory.exp_const ..

theorem horizon_survival (geom : Geometry F) (clocks : ℕ → Clock Δ) (S : State F C Δ)
    (c : C) (ℓ : ℚ) (fixed : ∀ r, (clocks r).ℓ=ℓ) (upper : ℓ≤2) (T : ℕ) :
    KMeansHistory.expect (KMeansHistory.run S (fun r => step geom (clocks r)) T)
        (fun s => ((s.old c).card:ℝ)) ≤ (1-(ℓ:ℝ)/2)^T*((S.old c).card:ℝ) := by
  induction T with
  | zero => simp [KMeansHistory.run,at_start]
  | succ r ih =>
    rw [KMeansHistory.run,KMeansHistory.tower]
    let L := KMeansHistory.run S (fun r => step geom (clocks r)) r
    have mono := KMeansHistory.exp_mono L
      (fun s => KMeansHistory.expect (step geom (clocks r) s) (fun t => ((t.old c).card:ℝ)))
      (fun s => (1-(ℓ:ℝ)/2)*((s.old c).card:ℝ))
      (fun a _ => by simpa only [fixed r] using one_step_survival geom (clocks r) a.2 c)
    rw [KMeansHistory.exp_mul] at mono
    have le : (ℓ:ℝ)≤2 := by exact_mod_cast upper
    have scaled := mul_le_mul_of_nonneg_left ih (show 0≤1-(ℓ:ℝ)/2 by linarith)
    rw [pow_succ]
    exact mono.trans (by nlinarith only [scaled])

#print axioms graphOK
#print axioms one_step_survival
#print axioms horizon_survival
end
end KMeansPhysicalCopies
