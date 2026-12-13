import RandomTickets
import RandomRetry
import ReachedRounds
namespace KMeansHistory
open scoped BigOperators

/-- Interpret the first bit as selecting a half interval and fill in the
lower bits recursively. This consumes exactly b independent bits. -/
def fairWord {M : Type → Type v} [Monad M] (bit : Unit → M Bool) : ℕ → M ℕ
  | 0 => pure 0
  | b+1 => do
    let high ← bit ()
    let low ← fairWord bit b
    pure (if high then 2^b+low else low)

def fairBit : Law Bool where
  atoms := [(1/2,false),(1/2,true)]
  nonneg := by simp
  total := by norm_num

def wordLaw (b : ℕ) := @fairWord Law lawMonad (fun _ => fairBit) b

theorem fairWord_mean (b : ℕ) (f : ℕ → ℝ) :
    expect (wordLaw b) f = (∑ i ∈ Finset.range (2^b), f i)/(2:ℝ)^b := by
  induction b generalizing f with
  | zero =>
    change expect (start 0) f = _
    simp [exp_start]
  | succ b ih =>
    change expect (bind fairBit (fun h => bind (wordLaw b) (fun i => start (if h then 2^b+i else i)))) f = _
    rw [tower]
    change (1/2:ℚ)*expect (bind (wordLaw b) _) f + ((1/2:ℚ)*expect (bind (wordLaw b) _) f + 0) = _
    simp only [tower,exp_start,Bool.false_eq_true,ite_false,ite_true]
    rw [ih,ih]
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, pow_succ]
    push_cast
    ring

theorem ticketAt_none (xs : List (ℕ × σ)) (i : ℕ) :
    ticketAt xs i = none ↔ (xs.map Prod.fst).sum ≤ i := by
  induction xs generalizing i with
  | nil => simp [ticketAt]
  | cons a xs ih =>
    obtain ⟨w,x⟩ := a
    by_cases h : i<w <;> simp [ticketAt,h,ih] <;> omega

/-- The subprobability of a single block returning each atom is exactly
D/2^b times its prescribed weight. Thus retries preserve the target law. -/
theorem one_block_exact (l : Law σ) (f : Option σ → ℝ) (zero : f none = 0) :
    let b := Nat.log2 (ticketDen l)+1
    expect (wordLaw b) (fun i => f (sampleBlock l i)) =
      (ticketDen l:ℝ)/(2:ℝ)^b * expect l (fun x => f (some x)) := by
  intro b
  let D := ticketDen l
  have cap : D ≤ 2^b := (ticket_block_size l).2
  have valid := ticketAt_exact l f
  change (∑ i ∈ Finset.range D, f (sampleBlock l i))/(D:ℝ) = _ at valid
  have pos : 0 < (D:ℝ) := by exact_mod_cast ticketDen_pos l
  have mass := (div_eq_iff pos.ne').mp valid
  rw [fairWord_mean]
  have add : 2^b = D+(2^b-D) := by omega
  conv_lhs => lhs; rw [add,Finset.sum_range_add]
  have none (i : ℕ) : sampleBlock l (D+i) = none :=
    (ticketAt_none _ _).mpr (by rw [ticketTable_total]; change D ≤ D+i; omega)
  simp_rw [none,zero]
  simp only [Finset.sum_const_zero,add_zero]
  rw [mass]
  ring

theorem block_accepts_half (l : Law σ) :
    (1/2:ℝ) ≤ expect (wordLaw (Nat.log2 (ticketDen l)+1))
      (fun i => if (sampleBlock l i).isSome then 1 else 0) := by
  have h := one_block_exact l (fun o => if o.isSome then 1 else 0) (by simp)
  simp only [Option.isSome_some,ite_true,exp_const,mul_one] at h
  rw [h]
  apply (le_div_iff₀ (by positivity)).mpr
  have cap : (2:ℝ)^(Nat.log2 (ticketDen l)+1) ≤ 2*ticketDen l := by exact_mod_cast (ticket_block_size l).1
  linarith

#print axioms one_block_exact
end KMeansHistory
