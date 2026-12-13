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

/-- Invalid graphs have zero support in graphLaw. The identity fallback
makes the transition total on all graphs. -/
def branchStep (S : State F C Δ) (G : Graph F Δ) (clock : Clock Δ) : KMeansHistory.Law (State F C Δ) :=
  if h : admissible S.active G then
    KMeansHistory.bind (actionLaw S.active G clock h) (fun w => KMeansHistory.start (advance S G h clock.B w))
  else KMeansHistory.start S

private theorem at_start {T : Type*} (s : T) (f : T → ℝ) :
    KMeansHistory.expect (KMeansHistory.start s) f = f s := by
  simp [KMeansHistory.expect,KMeansHistory.expList,KMeansHistory.start]

#print axioms graphOK
end
end KMeansPhysicalCopies
