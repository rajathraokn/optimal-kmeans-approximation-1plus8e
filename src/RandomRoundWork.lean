import RandomizedWork
import OrderedRound
import PhysicalSearchSize
import OpenRandomTransitionDenBits
import OpenRandomTicketScan
import OpenRandomBindWidth
namespace KMeansHistory

/-- Instrument the interval scan used for one block. The second coordinate
counts rows inspected, including a terminal positive match. -/
def countedTicketAt : List (ℕ × σ) → ℕ → Option σ × ℕ
  | [], _ => (none,0)
  | (w,x)::xs, i =>
    if i < w then (some x,1) else
      let tail := countedTicketAt xs (i-w)
      (tail.1,1+tail.2)

theorem countedTicketAt_spec (xs : List (ℕ × σ)) (i : ℕ) :
    (countedTicketAt xs i).1 = ticketAt xs i ∧
    (countedTicketAt xs i).2 = randomScanVisits (xs.map Prod.fst) i := by
  induction xs generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨w,x⟩ := a
    by_cases h : i<w <;> simp [countedTicketAt,ticketAt,randomScanVisits,h,ih]

theorem conditional_block_width (l : Law σ) (S B : ℕ) (rows : l.atoms.length ≤ S)
    (den : ∀ a ∈ l.atoms, a.1.den ≤ 2^B) :
    Nat.log2 (ticketDen l)+1 ≤ S*B+1 := by
  have cap := random_transition_den_bits (l.atoms.map Prod.fst) S B (by simpa using rows) (by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact den _ ha)
  have bound := Nat.log_mono_right (b := 2) cap
  rw [Nat.log_pow (by decide : 1 < 2),←Nat.log2_eq_log_two] at bound
  exact Nat.add_le_add_right bound 1

end KMeansHistory

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped Classical
noncomputable section

/-- Count the actual atoms of one physical step on any reached state. The
table includes repeated atoms and both graph-trigger branches. -/
theorem orderedRound_rows [LinearOrder F] [Fintype F] (s : State F X Δ) (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F X Δ → Graph F Δ → ℚ) :
    (orderedRound s geom clock threshold).atoms.length ≤ 8*(Fintype.card F*Δ+1)^12 := by
  rw [orderedRound_eq]
  unfold adaptiveStep
  exact (bind_size _ _ _ (fun G _ => branch_size s G _)).trans
    ((Nat.mul_le_mul_right _ (graph_size s geom clock)).trans (branch_polynomial _))

theorem orderedRound_scan [LinearOrder F] [Fintype F] (s : State F X Δ) (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F X Δ → Graph F Δ → ℚ) (ticket : ℕ) :
    let l := orderedRound s geom clock threshold
    (countedTicketAt (ticketTable l) ticket).1 = sampleBlock l ticket ∧
      (countedTicketAt (ticketTable l) ticket).2 ≤ 8*(Fintype.card F*Δ+1)^12 := by
  intro l
  obtain ⟨answer,work⟩ := countedTicketAt_spec (ticketTable l) ticket
  refine ⟨answer,?_⟩
  rw [work]
  apply (random_ticket_scan _ _).trans
  simpa only [ticketTable,List.length_map] using orderedRound_rows s geom clock threshold

/-- The expected fair bits used by one queried physical transition, uniformly
over block cutoffs, in terms of its actual encoded rational weights. -/
theorem orderedRound_expected_bits [LinearOrder F] (s : State F X Δ) (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F X Δ → Graph F Δ → ℚ) (cutoff : ℕ) :
    let l := orderedRound s geom clock threshold
    (Nat.log2 (ticketDen l)+1:ℝ) * (∑ i ∈ Finset.range cutoff, eventMass (ticketDrawLaw l i) Option.isNone)
      ≤ 2*((((l.atoms.map Prod.fst).map ratWord).flatten.length:ℝ)+1) := by
  intro l
  have cap := Nat.log_mono_right (b := 2) (ticketDen_bits l)
  rw [Nat.log_pow (by decide : 1 < 2),←Nat.log2_eq_log_two] at cap
  apply (ticket_expected_bits l cutoff).trans
  gcongr

#print axioms orderedRound_rows
#print axioms orderedRound_expected_bits
end
end KMeansPhysicalCopies
