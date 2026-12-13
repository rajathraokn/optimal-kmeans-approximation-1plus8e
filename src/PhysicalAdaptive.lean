import PhysicalHistories

/-! A heavy threshold can depend on the complete pre-round state and on
the realized dependency graph. Its choice precedes the branch coin. -/
namespace KMeansPhysicalCopies
open scoped BigOperators Classical
noncomputable section
universe u v
variable {F : Type u} {C : Type v} {Δ : ℕ}

def Clock.withThreshold (clock : Clock Δ) (Bth : ℚ) : Clock Δ :=
  {clock with B := Bth}

def adaptiveStep [SamplingOrder F] (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F C Δ → Graph F Δ → ℚ) (S : State F C Δ) : KMeansHistory.Law (State F C Δ) :=
  KMeansHistory.bind (asHistory (graphLaw S geom clock) (graphOK S geom clock).1)
    (fun G => branchStep S G (clock.withThreshold (threshold S G)))

end
end KMeansPhysicalCopies
