import RandomTickets

/-! Row selection for the k-means ticket sampler. The definition of `rank` below
is ported from OpenAI's Sampling/SamplerContext.lean, commit
231fff3d84657fd4e36282e32c099d048bbe6b68 (see vendor/LICENSE-OpenAI-Math).
On the upstream pin, BinaryInverseCDF.find_pack specifies its answer by this rank. -/

namespace KMeansHistory.OpenAITicketRank

def rank : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | w :: ws, v => if v < w then some 0 else (rank ws (v - w)).map Nat.succ

/-- Looking up the row returned by the upstream rank gives the project sampler's
exact result, including zero weights, duplicate outcomes and out-of-range tickets. -/
theorem lookup_rank (xs : List (ℕ × σ)) (v : ℕ) :
    (rank (xs.map Prod.fst) v).bind (fun j => (xs[j]?).map Prod.snd) = ticketAt xs v := by
  induction xs generalizing v with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨w, a⟩ := row
    by_cases h : v < w
    · simp [rank, ticketAt, h]
    · simp only [List.map_cons, rank, ticketAt, ite_eq_right h]
      rw [← ih (v - w)]
      cases rank (xs.map Prod.fst) (v - w) <;> rfl

theorem sampleBlock_eq_rank (l : Law σ) (v : ℕ) :
    sampleBlock l v =
      (rank ((ticketTable l).map Prod.fst) v).bind
        (fun j => ((ticketTable l)[j]?).map Prod.snd) :=
  (lookup_rank (ticketTable l) v).symm

#print axioms sampleBlock_eq_rank

end KMeansHistory.OpenAITicketRank
