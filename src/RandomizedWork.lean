import RandomTicketDraw
namespace KMeansHistory
open scoped BigOperators

theorem option_mass_total (l : Law (Option σ)) :
    eventMass l Option.isSome + eventMass l Option.isNone = 1 := by
  unfold eventMass
  rw [←exp_add]
  calc
    _ = expect l (fun _ => 1) := by
      apply congrArg
      funext x
      cases x <;> norm_num
    _ = 1 := exp_const l 1

/-- Probability of a ticket sampler having to request another fair-bit block. -/
theorem drawTickets_timeout (l : Law σ) (t : ℕ) :
    eventMass (ticketDrawLaw l t) Option.isNone = (1-ticketFraction l)^t := by
  have mass := drawTickets_exact l (fun x => if x.isSome then 1 else 0) (by simp) t
  simp only [Option.isSome_some, ite_true, exp_const, mul_one] at mass
  have both := option_mass_total (ticketDrawLaw l t)
  change eventMass (ticketDrawLaw l t) Option.isSome = _ at mass
  linarith

/-- The expected number of fair bits read up to any block cutoff is bounded
by twice the width of one block of the actual finite rational law. -/
theorem ticket_expected_bits (l : Law σ) (N : ℕ) :
    (Nat.log2 (ticketDen l)+1:ℝ) * (∑ i ∈ Finset.range N, eventMass (ticketDrawLaw l i) Option.isNone)
      ≤ 2*(Nat.log2 (ticketDen l)+1:ℝ) := by
  simp_rw [drawTickets_timeout]
  have bounds := ticketFraction_bounds l
  have bound := random_retry_work (1/2) (1-ticketFraction l) (by norm_num)
    (sub_nonneg.mpr bounds.2) (by linarith [bounds.1]) N
  norm_num at bound
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem retry_source (l : Law σ) (pass : σ → Bool) (N : ℕ) {w : ℚ} {x : σ}
    (hit : (w,some x) ∈ (retryLaw l pass N).atoms) : ∃ v, (v,x) ∈ l.atoms := by
  induction N generalizing w with
  | zero =>
    change (w,some x) ∈ (start (none : Option σ)).atoms at hit
    simp [start] at hit
  | succ N ih =>
    change (w,some x) ∈ (bind l (fun y => if pass y then start (some y) else retryLaw l pass N)).atoms at hit
    obtain ⟨parent,hp,child⟩ := List.mem_flatMap.mp hit
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp child
    have same : v.2 = some x := congrArg Prod.snd eq
    by_cases h : pass parent.2 = true
    · simp [h,start] at hv
      rw [hv] at same
      exact ⟨parent.1,by simpa only [←Option.some.inj same] using hp⟩
    · apply ih
      simpa only [h, Bool.false_eq_true, ite_false, ←same] using hv

/-- Restarting a batch with new randomness after timeout has geometric
failure and uses at most 3/2 batches in expectation at every cutoff. -/
theorem restart_batch (l : Law (Option σ)) (timeout : eventMass l Option.isNone ≤ 1/3) (N : ℕ) :
    eventMass (retryLaw l Option.isSome N) Option.isNone ≤ (1/3:ℝ)^N ∧
    (∑ i ∈ Finset.range N, eventMass (retryLaw l Option.isSome i) Option.isNone) ≤ 3/2 := by
  have total := option_mass_total l
  have success : 2/3 ≤ eventMass l Option.isSome := by linarith
  constructor
  · rw [retry_miss]
    apply pow_le_pow_left₀ (sub_nonneg.mpr (eventMass_bounds l Option.isSome).2)
    linarith
  · have h := retry_expected_draws l Option.isSome (2/3) (by norm_num) success N
    norm_num at h ⊢
    exact h

#print axioms restart_batch
#print axioms ticket_expected_bits
end KMeansHistory
