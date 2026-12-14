import KernelBoxInput

/-! A centered enclosure proved with finite differences. For any two points in
a four-dimensional box the difference of the function values has a linear
representation in their displacement, with one coefficient per coordinate in
the indicated interval. This invariant also applies at nonsmooth points. -/
namespace KMeansCentered
open KMeansBox
open scoped BigOperators

structure Jet where
  val : Box
  d : Fin 4 → Box

def const (B : Box) : Jet := ⟨B,fun _ => 0⟩
def var (B : Box) (axis : Fin 4) : Jet := ⟨B,fun i => if i=axis then 1 else 0⟩
def add (A B : Jet) : Jet := ⟨A.val+B.val,fun i => A.d i + B.d i⟩
def sub (A B : Jet) : Jet := ⟨A.val-B.val,fun i => A.d i - B.d i⟩
def mul (A B : Jet) : Jet := ⟨A.val*B.val, fun i => A.d i*B.val+A.val*B.d i⟩

variable {A B : Jet} {h : Fin 4 → ℝ} {a ac b bc : ℝ}

def inv (A : Jet) : Jet :=
  let v := A.val.invHalf
  ⟨v,fun i => (0-v*v)*A.d i⟩

end KMeansCentered
