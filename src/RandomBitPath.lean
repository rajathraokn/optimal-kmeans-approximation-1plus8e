import RandomizedWork
namespace KMeansHistory
open scoped BigOperators

/-- Each physical step reads precisely one block. An out-of-range word
returns a predetermined state, which must pass the same final cost check. -/
def drawBlock {M : Type → Type v} [Monad M] (bit : Unit → M Bool) (fallback : σ) (l : Law σ) : M σ := do
  let i ← fairWord bit (Nat.log2 (ticketDen l)+1)
  pure ((sampleBlock l i).getD fallback)

def blockLaw (fallback : σ) (l : Law σ) : Law σ :=
  bind (wordLaw (Nat.log2 (ticketDen l)+1)) (fun i => start ((sampleBlock l i).getD fallback))

theorem drawBlock_law (fallback : σ) (l : Law σ) :
    @drawBlock σ Law lawMonad (fun _ => fairBit) fallback l = blockLaw fallback l := rfl

theorem blockLaw_dominates (a : σ) (l : Law σ) (f : σ → ℝ) (nn : ∀ x, 0 ≤ f x) :
    (1/2:ℝ)*expect l f ≤ expect (blockLaw a l) f := by
  let g : Option σ → ℝ := fun o => o.elim 0 f
  have one := one_block_exact l g rfl
  change expect (wordLaw _) _ = ticketFraction l * expect l f at one
  have nonneg : 0 ≤ expect l f := by
    rw [←exp_const l 0]
    exact exp_mono _ _ _ (fun x _ => nn x.2)
  apply (mul_le_mul_of_nonneg_right (ticketFraction_bounds l).1 nonneg).trans
  rw [←one,blockLaw,tower]
  apply exp_mono
  intro x _
  rw [exp_start]
  cases h : sampleBlock l x.2 with
  | none => exact nn a
  | some _ => exact le_rfl

/-- After T single-block steps, every nonnegative statistic retains at least
2^(-T) times its expectation under the ideal conditional transitions. -/
theorem bitPath_dominates (a s : σ) (step : ℕ → σ → Law σ) (T : ℕ) (f : σ → ℝ) (nn : ∀ x, 0 ≤ f x) :
    (1/2:ℝ)^T*expect (run s step T) f ≤
      expect (@samplePath Law lawMonad σ (blockLaw a) s step T) f := by
  induction T generalizing f with
  | zero =>
    simp [samplePath,run]
    exact le_rfl
  | succ T ih =>
    change _*expect (bind (run s step T) (step T)) f ≤
      expect (bind (@samplePath Law lawMonad σ (blockLaw a) s step T) (fun x => blockLaw a (step T x))) f
    rw [tower,tower,pow_succ,mul_assoc]
    let h := fun x => expect (step T x) f
    have pos (x : σ) : 0 ≤ h x := by
      rw [←exp_const (step T x) 0]
      exact exp_mono _ _ _ (fun y _ => nn y.2)
    rw [←exp_mul]
    apply (ih (fun x => (1/2:ℝ)*h x) (fun x => mul_nonneg (by norm_num) (pos x))).trans
    apply exp_mono
    exact fun x _ => blockLaw_dominates a (step T x.2) f nn

#print axioms bitPath_dominates
end KMeansHistory
