import ClockSecant
import FrozenSecant
import TangentBridge

namespace KMeansCentered
open KMeansBox KMeansClock KMeansFrozen KMeansIntegerReplay
open scoped BigOperators

/-- Atoms that need a domain-specific enclosure before evaluating the
polynomial and positive-part operations common to the four endpoints. -/
inductive Slot | u | z | W | w | y | a | P | τ | fu | fz | t | t' | inv | inv'
  deriving DecidableEq

def lit (r : ℚ) : Jet := const (Box.point r)
def slots (B : Fin 4 → Box) (e e' : Bool) (t t' : ℚ) : Slot → Jet :=
  let x := var (B 0) 0
  let v := var (B 1) 1
  let U := var (B 2) 2
  let Z := var (B 3) 3
  let J := momentJet 1 x
  let I := sub (lit 1) (momentJet 0 x)
  let w := mul (sub (lit 1) x) v
  let P := mul (lit 4) J
  let τ := mul (lit (21/25)) J
  fun
  | .u => U | .z => Z | .W => sub (sub (lit 1) U) Z | .w => w | .y => add x w
  | .a => add (add (lit 1) (mul (lit 8) I)) (mul (mul (lit 2) P) w)
  | .τ => τ | .P => P
  | .fu => multiplierJet e (ratioJet U Z) | .fz => multiplierJet e' (ratioJet Z U)
  | .t => lit t | .t' => lit t' | .inv => inv (sub (lit 1) (mul τ (lit t)))
  | .inv' => inv (sub (lit 1) (mul τ (lit t')))

noncomputable def realSlots (p : Fin 4 → ℝ) (e e' : Bool) (t t' : ℚ) : Slot → ℝ :=
  let x := p 0; let v := p 1; let U := p 2; let Z := p 3
  let W := 1-U-Z; let w := (1-x)*v; let P := 4*slope x; let τ := 21/25*slope x
  fun
  | .u => U | .z => Z | .W => W | .w => w | .y => x+w | .P => P | .τ => τ
  | .a => 1+8*value x+2*P*w
  | .fu => multiplier e (U/W) | .fz => multiplier e' (Z/W)
  | .t => t | .t' => t' | .inv => 1/(1-τ*t) | .inv' => 1/(1-τ*t')

/-- The gap evaluated from the compact coordinates, using the unclamped
frozen multiplier. -/
noncomputable def physicalGap (p : Fin 4 → ℝ) (e e' b b' : Bool) (t t' : ℚ) : ℝ :=
  let S := realSlots p e e' t t'
  KMeansKernel.tangent e b (S .u) (S .z) (S .W) (S .t) (S .τ) (S .a) (S .P) (S .y) +
  KMeansKernel.tangent e' b' (S .z) (S .u) (S .W) (S .t') (S .τ) (S .a) (S .P) (S .y) -
  (2*(9+2*S .P*(S .w)^2)*(S .W)^2+S .fu*((S .z)^2-(S .W)^2)+S .fz*((S .u)^2-(S .W)^2))

end KMeansCentered
