import CountScore

namespace KMeansCountLaw
open KMeansHistory KMeansOpeningCount
open scoped BigOperators
variable {E : Type*} [DecidableEq E]

theorem variance_identity (l : KMeansHistory.Law Ω) (z : Ω → ℝ) :
    expect l (fun s => (z s-expect l z)^2) = expect l (fun s => (z s)^2)-(expect l z)^2 := by
  let m := expect l z
  have eq (s : Ω) : (z s-m)^2 = (z s)^2+(-2*m)*z s+m^2 := by ring
  change expect l (fun s => (z s-m)^2) = _
  simp_rw [eq]
  rw [exp_add,exp_add,exp_mul,exp_const]
  dsimp only [m]; ring

/-- Chebyshev directly on the reached list law, including repeated states. -/
theorem law_positive_tail (l : KMeansHistory.Law Ω) (z : Ω → ℝ) (r K : ℝ)
    (hr : 0<r) (neg : expect l z ≤ -r)
    (variance : expect l (fun s => (z s)^2)-(expect l z)^2 ≤ K) :
    expect l (fun s => if 0 < z s then 1 else 0) ≤ K/r^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  rw [mul_comm,← exp_mul]
  have low : expect l (fun s => r^2*(if 0<z s then 1 else 0)) ≤
      expect l (fun s => (z s-expect l z)^2) := by
    apply exp_mono
    intro b _
    by_cases h : 0<z b.2
    · simp only [if_pos h,mul_one]
      exact pow_le_pow_left₀ hr.le (by linarith) 2
    · simp [h,sq_nonneg]
  exact low.trans ((variance_identity l z).le.trans variance)

theorem compressed_tail (U : Finset E) (lst : KMeansSupport.Law (Finset E))
    (law : KMeansSupport.IsLaw lst) (p : E → ℚ) (a m : E → ℝ) (w : E → E → ℝ) (r K : ℝ)
    (mom : ∀ H ⊆ U, H.card≤4 → KMeansSupport.mean lst (KMeansSupport.hit H)=∏ j ∈ H, p j)
    (hr : 0<r)
    (negative : avg (fun e => (p e:ℝ)) (score a m w) U.toList ∅ ≤ -r)
    (var : avg (fun e => (p e:ℝ)) (fun s => (score a m w s)^2) U.toList ∅ -
      (avg (fun e => (p e:ℝ)) (score a m w) U.toList ∅)^2 ≤ K) :
    let l : KMeansHistory.Law (Finset E) := ⟨lst,law.1,law.2⟩
    expect l (fun s => if 0 < score a m w (U ∩ s) then 1 else 0) ≤ K/r^2 := by
  obtain ⟨mean,second⟩ := compressed_score_rational U lst law p a m w mom
  apply law_positive_tail _ (fun s => score a m w (U ∩ s)) r K hr (mean.le.trans negative)
  simpa only [mean,second] using var

/-- An explicit increment flag for the multiround union bound. -/
def badAt (size : σ → ℕ) (initial allowance : ℕ) (r : ℕ) (s : σ) : Bool :=
  decide (initial+r*allowance < size s)

theorem bad_next_le (size : σ → ℕ) (initial allowance r : ℕ) (s : σ) (next : KMeansHistory.Law σ)
    (good : badAt size initial allowance r s=false) :
    expect next (fun u => if badAt size initial allowance (r+1) u then 1 else 0) ≤
      expect next (fun u => if size s+allowance < size u then 1 else 0) := by
  have h : ¬ initial+r*allowance < size s := by simpa [badAt] using good
  apply exp_mono
  intro b _
  dsimp only [badAt]
  by_cases up : size s+allowance < size b.2
  · simp [up]; split <;> norm_num
  · have ok : ¬initial+(r+1)*allowance < size b.2 := by rw [Nat.add_mul]; omega
    simp [up,ok]

theorem history_count (initial : σ) (step : ℕ → σ → KMeansHistory.Law σ) (size : σ → ℕ)
    (allowance T : ℕ) (δ : ℝ) (risk : 0 ≤ δ)
    (one : ∀ r<T, ∀ b ∈ (run initial step r).atoms,
      expect (step r b.2) (fun u => if size b.2+allowance < size u then 1 else 0) ≤ δ) :
    expect (run initial step T) (fun u => if badAt size (size initial) allowance T u then 1 else 0) ≤ T*δ := by
  exact count_tail initial step _ δ risk (by simp [badAt]) T
    (fun r hr b hb good => (bad_next_le size _ _ r b.2 _ good).trans (one r hr b hb))

#print axioms compressed_tail
#print axioms history_count
end KMeansCountLaw
