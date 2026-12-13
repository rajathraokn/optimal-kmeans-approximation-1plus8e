import RationalChoices
import TerminalPacking

namespace KMeansCompletion
open KMeansHistory

/-- Select the least-price unit, delete every intersecting unit, and repeat.
Input order resolves equal prices. -/
def scan [LinearOrder J] [DecidableEq A] (unit : J → Finset A) (radius : J → ℚ) :
    ℕ → Finset J → Finset J
  | 0, _ => ∅
  | n+1, C =>
    if h : C.Nonempty then
      let i := sortedPick C radius (C.min' h)
      insert i (scan unit radius n (C.filter (fun j => Disjoint (unit i) (unit j))))
    else ∅

theorem pick_mem [LinearOrder J] (C : Finset J) (radius : J → ℚ) (h : C.Nonempty) :
    sortedPick C radius (C.min' h) ∈ C :=
  (sortedPick_spec C radius _ _ (C.min'_mem h)).1

theorem pick_le [LinearOrder J] (C : Finset J) (radius : J → ℚ) (h : C.Nonempty)
    {j : J} (hj : j ∈ C) : radius (sortedPick C radius (C.min' h)) ≤ radius j :=
  (sortedPick_spec C radius _ _ hj).2

end KMeansCompletion
