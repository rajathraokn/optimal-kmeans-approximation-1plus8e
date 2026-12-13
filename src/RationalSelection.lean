import FiniteHistory
import LocalReplacement

namespace KMeansHistory
open KMeansBudget

/-- Selection scans the listed leaves once; the order resolves equal costs. -/
def cheapest (price : σ → ℚ) : List σ → Option σ
  | [] => none
  | a::xs => match cheapest price xs with
      | none => some a
      | some b => if price a ≤ price b then some a else some b

theorem cheapest_none_iff (price : σ → ℚ) (xs : List σ) :
    cheapest price xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [cheapest]
  | cons a xs =>
    simp only [cheapest, List.cons_ne_nil, iff_false]
    cases e : cheapest price xs <;> simp
    split <;> simp

theorem cheapest_spec (price : σ → ℚ) (xs : List σ) (u : σ)
    (hu : cheapest price xs = some u) : u ∈ xs ∧ ∀ v ∈ xs, price u ≤ price v := by
  induction xs generalizing u with
  | nil => simp [cheapest] at hu
  | cons a xs ih =>
    cases hc : cheapest price xs with
    | none =>
      have hx := (cheapest_none_iff price xs).mp hc
      subst xs
      simp only [cheapest, Option.some.injEq] at hu
      subst u
      simp
    | some b =>
      obtain ⟨hb,hm⟩ := ih b hc
      by_cases h : price a ≤ price b
      · simp [cheapest,hc,h] at hu
        subst u
        exact ⟨by simp,fun v hv => (List.mem_cons.mp hv).elim
          (fun eq => eq ▸ le_rfl) (fun w => h.trans (hm v w))⟩
      · simp [cheapest,hc,h] at hu
        subst u
        exact ⟨List.mem_cons_of_mem _ hb,fun v hv => (List.mem_cons.mp hv).elim
          (fun eq => eq ▸ le_of_not_ge h) (hm v)⟩

/-- Rational cost for a feasible candidate set. Empty sets cost zero by
convention and are separately excluded by the eligibility predicate. -/
def rationalCost [DecidableEq X] (d : X → X → ℚ) (C S : Finset X) : ℚ :=
  if h : S.Nonempty then
    ∑ j ∈ C, ((S.image (d j)).min' (h.image _))^2
  else 0

theorem rationalCost_nonneg [DecidableEq X] (d : X → X → ℚ) (C S : Finset X) :
    0 ≤ rationalCost d C S := by
  unfold rationalCost
  split
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rfl

theorem rational_radius [PseudoMetricSpace X] (d : X → X → ℚ)
    (metric : ∀ i j, (d i j : ℝ) = dist i j) (S : Finset X) (hS : S.Nonempty) (j : X) :
    (((S.image (d j)).min' (hS.image _) : ℚ):ℝ) = radius S hS j := by
  let r := (S.image (d j)).min' (hS.image _)
  have hlo i (hi : i ∈ S) : r ≤ d j i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image (d j)) (hS.image _))
  apply le_antisymm
  · change (r:ℝ) ≤ dist j (nearest S hS j)
    rw [← metric]
    exact_mod_cast hlo _ (nearest_mem S hS j)
  · rw [← eq,metric]
    exact radius_le _ _ _ _ hi

theorem rationalCost_eq [DecidableEq X] [PseudoMetricSpace X] (d : X → X → ℚ)
    (metric : ∀ i j, (d i j : ℝ) = dist i j) (C S : Finset X) (hs : S.Nonempty) :
    (rationalCost d C S : ℝ) = squaredCost C S hs := by
  simp only [rationalCost,dif_pos hs,Rat.cast_sum,Rat.cast_pow,squaredCost]
  exact Finset.sum_congr rfl fun j _ => congrArg (·^2) (rational_radius d metric S hs j)

def candidates (l : Law σ) (eligible : σ → Bool) : List σ :=
  (l.atoms.map Prod.snd).filter eligible

def pick (l : Law σ) (eligible : σ → Bool) (price : σ → ℚ) : Option σ :=
  cheapest price (candidates l eligible)

theorem selected_cost (l : Law σ) (eligible : σ → Bool) (price : σ → ℚ)
    (hs : 0 < expect l (fun s => if eligible s then 1 else 0))
    (nn : ∀ a ∈ l.atoms, 0 ≤ price a.2) :
    ∃ u, pick l eligible price = some u ∧ u ∈ candidates l eligible ∧
      (price u:ℝ)*expect l (fun s => if eligible s then 1 else 0) ≤
        expect l (fun s => (price s:ℝ)) := by
  cases h : cheapest price (candidates l eligible) with
  | none =>
    have empty := (cheapest_none_iff _ _).mp h
    have le : expect l (fun s => if eligible s then 1 else 0) ≤ expect l (fun _ => 0) := by
      apply exp_mono
      intro a ha
      cases he : eligible a.2 with
      | false => simp
      | true =>
        have mem : a.2 ∈ candidates l eligible := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a,ha,rfl⟩,he⟩
        simp [empty] at mem
    rw [exp_const] at le
    linarith
  | some u =>
    obtain ⟨hu,least⟩ := cheapest_spec _ _ _ h
    refine ⟨u,h,hu,?_⟩
    rw [← exp_mul]
    apply exp_mono
    intro a ha
    split
    · rename_i he
      simp only [mul_one]
      exact_mod_cast least a.2 (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a,ha,rfl⟩,he⟩)
    · simp only [mul_zero]
      exact_mod_cast nn a ha

end KMeansHistory
