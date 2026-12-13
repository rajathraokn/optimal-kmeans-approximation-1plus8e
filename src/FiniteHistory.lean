import Mathlib.Tactic
import KMeansAccumulation

/-! Finite rational laws and the distribution actually reached after T rounds.
Equal states at different leaves may appear more than once. -/
namespace KMeansHistory

structure Law (σ : Type*) where
  atoms : List (ℚ × σ)
  nonneg : ∀ a ∈ atoms, 0 ≤ a.1
  total : (atoms.map Prod.fst).sum = 1

def start (s : σ) : Law σ where
  atoms := [(1,s)]
  nonneg := by simp
  total := by simp

private def scaled (w : ℚ) (xs : List (ℚ × σ)) : List (ℚ × σ) :=
  xs.map (fun x => (w*x.1,x.2))

private theorem scaled_total (w : ℚ) (xs : List (ℚ × σ)) :
    ((scaled w xs).map Prod.fst).sum = w*(xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp [scaled]
  | cons a xs ih =>
    simp only [scaled, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [ih]

private theorem expanded_total (xs : List (ℚ × σ)) (next : σ → Law τ) :
    ((xs.flatMap fun x => scaled x.1 (next x.2).atoms).map Prod.fst).sum =
        (xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, scaled_total,
      Law.total, mul_one, List.map_cons, List.sum_cons, ih]

/-- Enumerate each reached history and multiply its conditional probabilities. -/
def bind (l : Law σ) (next : σ → Law τ) : Law τ where
  atoms := l.atoms.flatMap fun x => scaled x.1 (next x.2).atoms
  nonneg := by
    intro a ha
    obtain ⟨parent,hp,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact mul_nonneg (l.nonneg _ hp) ((next parent.2).nonneg _ hb)
  total := (expanded_total l.atoms next).trans l.total

def run (s : σ) (step : ℕ → σ → Law σ) : ℕ → Law σ
  | 0 => start s
  | n+1 => bind (run s step n) (step n)

noncomputable def expList (xs : List (ℚ × σ)) (f : σ → ℝ) : ℝ :=
  (xs.map fun a => (a.1:ℝ)*f a.2).sum

@[simp] theorem exp_cons (x : ℚ × σ) (xs : List (ℚ × σ)) (f : σ → ℝ) :
    expList (x::xs) f = (x.1:ℝ)*f x.2+expList xs f := rfl

noncomputable def expect (l : Law σ) (f : σ → ℝ) : ℝ := expList l.atoms f

private theorem scale_exp (w : ℚ) (xs : List (ℚ × σ)) (f : σ → ℝ) :
    expList (scaled w xs) f = (w:ℝ)*expList xs f := by
  induction xs with
  | nil => simp [expList,scaled]
  | cons a xs ih =>
    simp only [scaled, expList, List.map_cons, List.sum_cons, mul_add, Rat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem bind_expList (xs : List (ℚ × σ)) (next : σ → Law τ) (f : τ → ℝ) :
    expList (xs.flatMap fun a => scaled a.1 (next a.2).atoms) f =
      expList xs (fun s => expect (next s) f) := by
  induction xs with
  | nil => simp [expList]
  | cons a xs ih =>
    rw [List.flatMap_cons]
    have append (a b : List (ℚ × τ)) : expList (a++b) f = expList a f+expList b f := by
      simp [expList]
    rw [append,scale_exp,ih]
    rfl

theorem tower (l : Law σ) (step : σ → Law τ) (f : τ → ℝ) :
    expect (bind l step) f = expect l (fun s => expect (step s) f) :=
  bind_expList l.atoms step f

theorem exp_const (l : Law σ) (r : ℝ) : expect l (fun _ => r) = r := by
  have aux (xs : List (ℚ × σ)) : expList xs (fun _ => r) = (((xs.map Prod.fst).sum : ℚ):ℝ)*r := by
    induction xs with
    | nil => simp [expList]
    | cons a xs ih =>
      simp only [exp_cons, List.map_cons, List.sum_cons, Rat.cast_add, add_mul, ih]
  rw [expect,aux,l.total]
  simp

theorem exp_mono (l : Law σ) (f h : σ → ℝ)
    (bound : ∀ a ∈ l.atoms, f a.2 ≤ h a.2) : expect l f ≤ expect l h := by
  have aux (xs : List (ℚ × σ)) (nn : ∀ a ∈ xs, 0 ≤ a.1)
      (le : ∀ a ∈ xs, f a.2 ≤ h a.2) : expList xs f ≤ expList xs h := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (le a (by simp)) (by exact_mod_cast nn a (by simp))
      · exact ih (fun a ha => nn a (by simp [ha])) (fun a ha => le a (by simp [ha]))
  exact aux l.atoms l.nonneg bound

theorem exp_add (l : Law σ) (f h : σ → ℝ) :
    expect l (fun s => f s+h s) = expect l f+expect l h := by
  suffices q : ∀ xs : List (ℚ × σ), expList xs (fun s => f s+h s) = expList xs f+expList xs h from q _
  intro xs
  induction xs with
  | nil => simp [expList]
  | cons a xs ih =>
    simp only [exp_cons, ih]
    ring

theorem exp_mul (l : Law σ) (r : ℝ) (f : σ → ℝ) :
    expect l (fun s => r*f s) = r*expect l f := by
  suffices q : ∀ xs : List (ℚ × σ), expList xs (fun s => r*f s) = r*expList xs f from q _
  intro xs
  induction xs with
  | nil => simp [expList]
  | cons a xs ih =>
    simp only [exp_cons, ih]
    ring

/-- Count failures per reached history, including histories that failed earlier.
Only a one-step escape bound from eligible parents is needed. -/
theorem count_tail (s : σ) (step : ℕ → σ → Law σ) (bad : ℕ → σ → Bool) (δ : ℝ)
    (hn : 0 ≤ δ) (initial : bad 0 s = false) (T : ℕ)
    (escape : ∀ r < T, ∀ a ∈ (run s step r).atoms, bad r a.2 = false →
      expect (step r a.2) (fun u => if bad (r+1) u then 1 else 0) ≤ δ) :
    expect (run s step T) (fun u => if bad T u then 1 else 0) ≤ (T:ℝ)*δ := by
  induction T with
  | zero => simp [run,start,expect,expList,initial]
  | succ t ih =>
    have prev := ih (fun r hr => escape r (by omega))
    rw [run,tower]
    let b := fun u => if bad t u then (1:ℝ) else 0
    have link : expect (run s step t)
        (fun a => expect (step t a) (fun u => if bad (t+1) u then 1 else 0)) ≤
        expect (run s step t) (fun a => b a+δ) := by
      apply exp_mono
      intro a ha
      cases h : bad t a.2 with
      | false => simpa [b,h] using escape t (by omega) a ha h
      | true =>
        have le : expect (step t a.2) (fun u => if bad (t+1) u then 1 else 0) ≤
            expect (step t a.2) (fun _ => 1) := by
          apply exp_mono
          intro z _
          split <;> norm_num
        rw [exp_const] at le
        simpa [b,h] using le.trans (le_add_of_nonneg_right hn)
    rw [exp_add,exp_const] at link
    dsimp [b] at link
    push_cast
    linarith

end KMeansHistory
