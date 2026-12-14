import KnotSecant

namespace KMeansCentered
open KMeansBox KMeansFrozen

open private KMeansFrozen.q0 KMeansFrozen.rows KMeansFrozen.table_agrees from FrozenMultiplier

def frozenSlope (e : Bool) (B : Box) : Box := tableSlope e B KMeansFrozen.q0 KMeansFrozen.rows

private theorem frozenSorted : sorted KMeansFrozen.q0 KMeansFrozen.rows := by
  dsimp [sorted,KMeansFrozen.rows]
  decide +kernel

/-- The slopes of the segments actually intersected by the radius box bound
the secant of the original frozen multiplier, including crossings of knots. -/
theorem frozen_secant (e : Bool) (B : Box) {u v : ℝ} (hu : B.holds u) (hv : B.holds v) :
    ∃ k : ℝ, (frozenSlope e B).holds k ∧ multiplier e u-multiplier e v=k*(u-v) := by
  simpa only [frozenSlope,KMeansFrozen.table_agrees] using table_secant e B KMeansFrozen.q0 KMeansFrozen.rows frozenSorted u v hu hv

def multiplierJet (e : Bool) (A : Jet) : Jet :=
  ⟨multiplierBox e A.val,fun i => frozenSlope e A.val * A.d i⟩

def invPos (b : Box) : Box := ⟨1/b.hi,1/b.lo⟩

/-- Tight finite-difference enclosure of U/(1-U-Z). -/
def ratioJet (U Z : Jet) : Jet :=
  let W := (1:Box)-U.val-Z.val
  let R := invPos W
  let D := R*R
  ⟨U.val*R,fun i => ((1-Z.val)*U.d i+U.val*Z.d i)*D⟩

end KMeansCentered
