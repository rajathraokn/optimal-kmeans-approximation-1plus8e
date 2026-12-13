import Mathlib.Tactic
namespace KMeansHistory
noncomputable section
open scoped BigOperators

/-- The counted interval lookup visits each stored weight at most once, even when zero and repeated weights occur. -/
def randomScanVisits : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w::ws, i => if i < w then 1 else 1 + randomScanVisits ws (i-w)

theorem random_ticket_scan (ws : List ℕ) (i : ℕ) : randomScanVisits ws i ≤ ws.length :=
  by
    induction ws generalizing i with
    | nil => simp [randomScanVisits]
    | cons w ws ih =>
      simp only [randomScanVisits, List.length_cons]
      split
      · omega
      · have h := ih (i-w)
        omega
#print axioms random_ticket_scan
end
end KMeansHistory
