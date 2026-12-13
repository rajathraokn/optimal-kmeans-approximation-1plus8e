import RandomizedAlgorithm
import RandomBitPath
namespace KMeansHistory
open KMeansBudget

/-- Count consumed blocks while sourcing their bits from a supplied tape.
Row j is the j-th fresh block. Position zero is the first bit in its row. -/
def tapeBitAt (row : ℕ → Bool) (_ : Unit) : StateM ℕ Bool := fun i => (row i,i+1)

def meteredBlock (tape : ℕ → ℕ → Bool) (fallback : σ) (l : Law σ) : StateM ℕ σ :=
  fun j => (Id.run ((drawBlock (tapeBitAt (tape j)) fallback l).run' 0),j+1)

theorem fairWord_tape_bits (row : ℕ → Bool) (n i : ℕ) :
    ((fairWord (tapeBitAt row) n).run i).2 = i+n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change ((fairWord (tapeBitAt row) n).run (i+1)).2 = _
    rw [ih]
    omega

theorem block_tape_bits (row : ℕ → Bool) (fallback : σ) (l : Law σ) (i : ℕ) :
    ((drawBlock (tapeBitAt row) fallback l).run i).2 = i+(Nat.log2 (ticketDen l)+1) :=
  fairWord_tape_bits row (Nat.log2 (ticketDen l)+1) i

def usesAtMost (f : StateM ℕ σ) (budget : ℕ) :=
  ∀ c, (f.run c).2 ≤ c+budget

theorem path_blocks (tape : ℕ → ℕ → Bool) (a s : σ) (step : ℕ → σ → Law σ) (n c : ℕ) :
    ((samplePath (meteredBlock tape a) s step n).run c).2 = c+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((samplePath (meteredBlock tape a) s step n).run c).2+1 = _
    omega

theorem retry_uses (draw : Unit → StateM ℕ σ) (pass : σ → Bool) (t b : ℕ)
    (bound : usesAtMost (draw ()) b) : usesAtMost (retryWith draw pass t) (t*b) := by
  induction t with
  | zero => intro c; change c ≤ c+0*b; simp
  | succ t ih =>
    intro c
    let r := (draw ()).run c
    have hc : r.2 ≤ c+b := bound c
    change ((if pass r.1 then pure (some r.1) else retryWith draw pass t).run r.2).2 ≤ _
    split
    · change r.2 ≤ _
      rw [Nat.succ_mul]
      omega
    · have h := ih r.2
      rw [Nat.succ_mul]
      omega

theorem drawPlan_blocks (tape : ℕ → ℕ → Bool) (fallback : σ) [DecidableEq X] (P : Plan X σ)
    (d : X → X → ℚ) (C G : Finset X) (k c fuel : ℕ) (β L : ℚ) :
    usesAtMost (drawPlan (meteredBlock tape fallback) P d C G k c fuel β L) (fuel*P.rounds) := by
  intro j
  exact retry_uses (fun _ => samplePath (meteredBlock tape fallback) P.startState P.step P.rounds)
    (trialPass P d C G k c β L) fuel P.rounds (fun i =>
      (path_blocks tape fallback P.startState P.step P.rounds i).le) j

theorem collect_uses (draw : G → StateM ℕ (Option X)) (gs : List G) (b : ℕ)
    (cap : ∀ g ∈ gs, usesAtMost (draw g) b) : usesAtMost (collectAnswers draw gs) (gs.length*b) := by
  induction gs with
  | nil => intro c; change c ≤ c+0*b; simp
  | cons g gs ih =>
    intro c
    let r := (draw g).run c
    have hc : r.2 ≤ c+b := cap g (List.mem_cons_self ..) c
    have rest := ih (fun x hx => cap x (List.mem_cons_of_mem _ hx)) r.2
    change ((match r.1 with
      | none => pure none
      | some x => do
        let tail ← collectAnswers draw gs
        pure (tail.map (fun xs => (g,x)::xs))).run r.2).2 ≤ _
    cases h : r.1 with
    | none => change r.2 ≤ _; simp only [List.length_cons,Nat.succ_mul]; omega
    | some x =>
      change ((collectAnswers draw gs).run r.2).2 ≤ _
      simp only [List.length_cons,Nat.succ_mul]
      omega

theorem drawExact_blocks [LinearOrder X] (draw : Finset X → StateM ℕ (Option (Finset X)))
    (d : X → X → ℚ) (C F : Finset X) (k t c b : ℕ)
    (cap : ∀ G ∈ queryList d F t, usesAtMost (draw G) b) :
    usesAtMost (drawExact draw d C F k t c) ((queryList d F t).length*b) := by
  intro i
  exact collect_uses draw _ b cap i

#print axioms drawExact_blocks
end KMeansHistory
