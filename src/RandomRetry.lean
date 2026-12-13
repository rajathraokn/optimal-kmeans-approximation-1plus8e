import RandomizedRestriction
namespace KMeansHistory
open scoped BigOperators

/-- Try independent draws until the first acceptance or exhaustion of the
supplied budget. The draw receives a fresh invocation only after rejection. -/
def retryWith {M : Type u → Type v} [Monad M] {σ : Type u} (draw : Unit → M σ)
    (pass : σ → Bool) : ℕ → M (Option σ)
  | 0 => pure none
  | t+1 => do
    let x ← draw ()
    if pass x then pure (some x) else retryWith draw pass t

def retryLaw (law : Law σ) (pass : σ → Bool) (t : ℕ) :=
  @retryWith Law lawMonad σ (fun _ => law) pass t

theorem retry_miss (law : Law σ) (pass : σ → Bool) (t : ℕ) :
    eventMass (retryLaw law pass t) Option.isNone = (1-eventMass law pass)^t := by
  induction t with
  | zero =>
    change eventMass (start none) Option.isNone = _
    simp [eventMass,start,expect,expList]
  | succ t ih =>
    change expect (bind law (fun x => if pass x then start (some x) else retryLaw law pass t)) _ = _
    rw [tower]
    let m := (1-eventMass law pass)^t
    have eq (x : σ) : expect (if pass x then start (some x) else retryLaw law pass t)
        (fun u => if u.isNone then 1 else 0) = m + (-m)*(if pass x then 1 else 0) := by
      cases h : pass x
      · simp only [Bool.false_eq_true,ite_false,mul_zero,add_zero]
        exact ih
      · simp [expect,expList,start]
    simp_rw [eq]
    rw [exp_add,exp_const,exp_mul,pow_succ]
    change m+-m*eventMass law pass = m*(1-eventMass law pass)
    ring

theorem retry_accepted (law : Law σ) (pass : σ → Bool) (t : ℕ) (u : σ)
    (reached : ∃ w, (w,some u) ∈ (retryLaw law pass t).atoms) : pass u = true := by
  induction t with
  | zero =>
    change ∃ w, (w,some u) ∈ (start none).atoms at reached
    simp [start] at reached
  | succ t ih =>
    obtain ⟨w,hw⟩ := reached
    change (w,some u) ∈ (bind law (fun x => if pass x then start (some x) else retryLaw law pass t)).atoms at hw
    obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp hw
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hit
    have same : q.2=some u := congrArg Prod.snd eq
    by_cases h : pass v.2 = true
    · simp [h,start] at hq
      rw [hq] at same
      exact (Option.some.inj same) ▸ h
    · simp [h] at hq
      apply ih
      exact ⟨q.1,by simpa only [←same] using hq⟩

/-- The expected number of draws made before truncation is the sum of
the probabilities of reaching each draw. The same 1/s bound works for
every truncation and hence for the nonnegative infinite expectation. -/
theorem retry_expected_draws (law : Law σ) (pass : σ → Bool) (s : ℝ)
    (sp : 0 < s) (mass : s ≤ eventMass law pass) (N : ℕ) :
    ∑ i ∈ Finset.range N, eventMass (retryLaw law pass i) Option.isNone ≤ 1/s := by
  simp_rw [retry_miss]
  exact random_retry_work s _ sp (sub_nonneg.mpr (eventMass_bounds law pass).2)
    (sub_le_sub_left mass _) N

theorem retry_eventually (law : Law σ) (pass : σ → Bool) (pos : 0 < eventMass law pass) :
    Filter.Tendsto (fun n => eventMass (retryLaw law pass n) Option.isNone) Filter.atTop (nhds 0) := by
  simp_rw [retry_miss]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (eventMass_bounds law pass).2) (by linarith)

#print axioms retry_expected_draws
end KMeansHistory
