import ClaudeStageAssembly

namespace KMeansLP
open KMeansGridInput
variable {X : Type} [LinearOrder X]

def representative (R : Finset X) (cost : X → ℚ) (d : X → X → ℚ) (M : ℚ) (j : X) : X :=
  let good := R.filter (fun s => cost s ≤ cost j ∧ (d s j)^2 ≤ 4*M^2*cost j)
  if h : good.Nonempty then good.min' h else j

theorem representative_spec (R : Finset X) (cost : X → ℚ) (d : X → X → ℚ) (M : ℚ) (j : X)
    (ex : ∃ s ∈ R, cost s ≤ cost j ∧ (d s j)^2 ≤ 4*M^2*cost j) :
    let s := representative R cost d M j
    s ∈ R ∧ cost s ≤ cost j ∧ (d s j)^2 ≤ 4*M^2*cost j := by
  let good := R.filter (fun s => cost s ≤ cost j ∧ (d s j)^2 ≤ 4*M^2*cost j)
  obtain ⟨s, hs, h⟩ := ex
  have hn : good.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs,h⟩⟩
  have hm := Finset.mem_filter.mp (good.min'_mem hn)
  have eq : representative R cost d M j = good.min' hn := by
    change (if h : good.Nonempty then good.min' h else j) = _
    rw [dite_eq_left hn]
  simpa only [eq] using hm

def keepCounts {α : Type*} [DecidableEq α] (A : α → ℕ) : List α → ℕ → α → ℕ
  | [], _, _ => 0
  | a::xs, n, e => if e = a then min n (A a) else keepCounts A xs (n-min n (A a)) e

theorem keepCounts_le {α : Type*} [DecidableEq α] (A : α → ℕ) (xs : List α) (n : ℕ) (e : α) :
    keepCounts A xs n e ≤ A e := by
  induction xs generalizing n with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    by_cases h : e = a
    · subst e
      simpa only [keepCounts, ite_true] using min_le_right n (A a)
    · simpa only [keepCounts, ite_eq_right h] using ih (n-min n (A a))

theorem keepCounts_sum {α : Type*} [DecidableEq α] (A : α → ℕ) (xs : List α) (n : ℕ) (nd : xs.Nodup) :
    (xs.map (keepCounts A xs n)).sum = min n (xs.map A).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨outside, tail⟩ := List.nodup_cons.mp nd
    have eq : xs.map (keepCounts A (a::xs) n) = xs.map (keepCounts A xs (n-min n (A a))) := by
      apply List.map_congr_left
      intro e he
      have ne : e ≠ a := fun h => outside (h ▸ he)
      exact ite_eq_right ne
    simp only [List.map_cons, List.sum_cons, eq, ih _ tail]
    simp only [keepCounts, ite_true]
    omega

def retained {α : Type*} [LinearOrder α] (E : Finset α) (A : α → ℕ) (n : ℕ) : α → ℕ :=
  keepCounts A (E.sort (· ≤ ·)) n

theorem retained_spec {α : Type*} [LinearOrder α] (E : Finset α) (A : α → ℕ) (n : ℕ)
    (h : n ≤ ∑ e ∈ E, A e) :
    (∀ e, retained E A n e ≤ A e) ∧ ∑ e ∈ E, retained E A n e = n := by
  refine ⟨keepCounts_le A _ n, ?_⟩
  have conv (f : α → ℕ) : ((E.sort (· ≤ ·)).map f).sum = ∑ e ∈ E, f e := by
    simpa only [Finset.sort_toFinset] using (List.sum_toFinset f (E.sort_nodup (· ≤ ·))).symm
  rw [← conv, retained, keepCounts_sum _ _ _ (E.sort_nodup _), conv, min_eq_left h]

#print axioms representative_spec
#print axioms retained_spec
end KMeansLP
