import RandomFairBits
namespace KMeansHistory

def drawTickets {M : Type → Type v} [Monad M] (bit : Unit → M Bool) (l : Law σ) : ℕ → M (Option σ)
  | 0 => pure none
  | t+1 => do
    let i ← fairWord bit (Nat.log2 (ticketDen l)+1)
    match sampleBlock l i with
    | none => drawTickets bit l t
    | some x => pure (some x)

def ticketDrawLaw (l : Law σ) (t : ℕ) := @drawTickets σ Law lawMonad (fun _ => fairBit) l t

noncomputable def ticketFraction (l : Law σ) : ℝ := (ticketDen l:ℝ)/2^(Nat.log2 (ticketDen l)+1)

theorem ticketFraction_bounds (l : Law σ) : 1/2 ≤ ticketFraction l ∧ ticketFraction l ≤ 1 := by
  constructor
  · have cap : (2:ℝ)^(Nat.log2 (ticketDen l)+1) ≤ 2*ticketDen l := by exact_mod_cast (ticket_block_size l).1
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast (ticket_block_size l).2

/-- After t fair blocks the unnormalized law of returned atoms is exactly
the target law times 1-(1-D/2^b)^t. The remaining mass is timeout. -/
theorem drawTickets_exact (l : Law σ) (f : Option σ → ℝ) (zero : f none=0) (t : ℕ) :
    expect (ticketDrawLaw l t) f =
      (1-(1-ticketFraction l)^t)*expect l (fun x => f (some x)) := by
  induction t with
  | zero =>
    change expect (start none) f = _
    simp [exp_start,zero]
  | succ t ih =>
    let b := Nat.log2 (ticketDen l)+1
    let c := expect (ticketDrawLaw l t) f
    let r := ticketFraction l
    let g (x : Option σ) := if x.isSome then (1:ℝ) else 0
    have accept := one_block_exact l g (by simp [g])
    change expect (wordLaw b) (fun i => g (sampleBlock l i)) = r*expect l (fun x => g (some x)) at accept
    simp only [g,Option.isSome_some,ite_true,exp_const,mul_one] at accept
    have step := one_block_exact l f zero
    change expect (wordLaw b) _ = r*expect l _ at step
    change expect (bind (wordLaw b) (fun i => match sampleBlock l i with
      | none => ticketDrawLaw l t | some x => start (some x))) _ = _
    rw [tower]
    have eq (i : ℕ) : expect (match sampleBlock l i with
          | none => ticketDrawLaw l t | some x => start (some x)) f =
        (f (sampleBlock l i)+c)+(-c)*g (sampleBlock l i) := by
      cases h : sampleBlock l i with
      | none => simp [g,zero,c]
      | some x => simp [g,exp_start]
    simp_rw [eq]
    rw [exp_add,exp_add,exp_mul,exp_const,step]
    change (r*expect l _+c)+ -c*expect (wordLaw b) (fun i => if (sampleBlock l i).isSome then 1 else 0) = _
    rw [accept]
    dsimp only [c,r]
    rw [ih,pow_succ]
    ring

theorem drawTickets_limit (l : Law σ) (f : Option σ → ℝ) (zero : f none=0) :
    Filter.Tendsto (fun n => expect (ticketDrawLaw l n) f) Filter.atTop (nhds (expect l (fun x => f (some x)))) := by
  simp only [drawTickets_exact l f zero]
  have bounds := ticketFraction_bounds l
  have limit := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr bounds.2)
    (show 1-ticketFraction l < 1 by linarith [bounds.1])
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub limit).mul (tendsto_const_nhds (x := expect l (fun x => f (some x))))

#print axioms drawTickets_limit
end KMeansHistory
