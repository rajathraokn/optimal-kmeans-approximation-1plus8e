import AssignmentCertificate
import Mathlib.Tactic
namespace KMeansLP
open KMeansHistory Computability
open scoped BigOperators

-- Port (Lean 4.34.1): `DecidableEq (Row _ _)` (a six-fold nested sum) exceeds the default
-- instance-synthesis size; the 4.20.1 build found the same instance with the default.
set_option synthInstance.maxSize 1024

def ascending (S : Finset (Fin n)) := S.attach.sort (· ≤ ·)

def columns (C F : Finset (Fin n)) : List (Col C F) :=
  ((ascending C).product (ascending F)).map Sum.inl ++ (ascending F).map Sum.inr

def constraintRows (C F : Finset (Fin n)) : List (Row C F) :=
  let J := ascending C
  let G := ascending F
  let pairs := J.product G
  J.map service ++ pairs.map (fun p => link p.1 p.2) ++ [budget] ++ G.map upper ++
    pairs.map (fun p => xLower p.1 p.2) ++ G.map yLower

end KMeansLP
