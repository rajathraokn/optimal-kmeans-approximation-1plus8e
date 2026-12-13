import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Exact-budget conversion for squared distances, Appendix A.1 of
Byrka et al. The enumerable candidate family uses only the input facility
set and the integer t. A nearest-optimum map appears only in its proof. -/
namespace KMeansBudget
open scoped BigOperators

/-- All words of length at most t over the supplied finite alphabet. -/
def guesses (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | t+1 =>
    let tails := guesses alphabet t
    [] :: alphabet.flatMap (fun a => tails.map (List.cons a))

theorem mem_guesses (alphabet : List A) (t : ℕ) (w : List A) :
    w ∈ guesses alphabet t ↔ w.length ≤ t ∧ ∀ a ∈ w, a ∈ alphabet := by
  induction t generalizing w with
  | zero => cases w <;> simp [guesses]
  | succ t ih =>
    cases w with
    | nil => simp [guesses]
    | cons a w => simp [guesses, List.mem_flatMap, List.mem_map, ih, and_assoc,
                           and_left_comm, and_comm]

theorem guesses_count (alphabet : List A) (t : ℕ) :
    (guesses alphabet t).length ≤ (1+alphabet.length)^t := by
  induction t with
  | zero => simp [guesses]
  | succ t ih =>
    have h : (alphabet.flatMap (fun a => (guesses alphabet t).map (List.cons a))).length =
        alphabet.length*(guesses alphabet t).length := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
    simp only [guesses, List.length_cons, h, pow_succ]
    have hn : 1 ≤ (1+alphabet.length)^t := Nat.one_le_pow _ _ (by omega)
    nlinarith only [Nat.mul_le_mul_left alphabet.length ih, hn]

section Geometry
variable {X : Type*} [PseudoMetricSpace X]

/-- Largest-radius-first packing, with open exclusion balls. -/
private theorem packing (r : X → ℝ) (D : Finset X) (hpos : ∀ i ∈ D, 0 < r i) :
    ∃ S ⊆ D, (∀ i ∈ D, ∃ p ∈ S, dist p i < r p) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → max (r p) (r q) ≤ dist p q := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with h | h
    · subst D; exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
    obtain ⟨a, ha, biggest⟩ := D.exists_max_image r h
    let T := D.filter (fun q => r a ≤ dist a q)
    have ssub : T ⊂ D := Finset.filter_ssubset.mpr
      ⟨a, ha, by simpa using not_le.mpr (hpos a ha)⟩
    obtain ⟨S, hST, covers, sep⟩ := ih T ssub (fun i hi => hpos i (Finset.mem_filter.mp hi).1)
    have sD : S ⊆ D := fun i hi => (Finset.mem_filter.mp (hST hi)).1
    have away (i) (hi : i ∈ S) : max (r a) (r i) ≤ dist a i :=
      max_le ((Finset.mem_filter.mp (hST hi)).2)
        ((biggest i (sD hi)).trans (Finset.mem_filter.mp (hST hi)).2)
    refine ⟨insert a S, Finset.insert_subset ha sD, ?_, ?_⟩
    · intro i hi
      by_cases far : r a ≤ dist a i
      · obtain ⟨p,hp,hh⟩ := covers i (Finset.mem_filter.mpr ⟨hi,far⟩)
        exact ⟨p,Finset.mem_insert_of_mem hp,hh⟩
      · exact ⟨a, Finset.mem_insert_self _ _, lt_of_not_ge far⟩
    · intro p hp q hq hne
      rcases Finset.mem_insert.mp hp with pA | pS
      · rcases Finset.mem_insert.mp hq with qA | qS
        · exact (hne (pA.trans qA.symm)).elim
        · rw [pA]; exact away q qS
      · rcases Finset.mem_insert.mp hq with qA | qS
        · rw [qA, max_comm, dist_comm p a]; exact away p pS
        · exact sep p pS q qS hne

noncomputable def clientsNear (C : Finset X) (i : X) (r : ℝ) :=
  C.filter (fun j => dist i j < r/3)

noncomputable def restricted (F : Finset X) (w : List (X × X)) : Finset X := by
  classical
  exact F.filter (fun j => ∀ p ∈ w, dist p.1 p.2 ≤ dist p.1 j)

/-- An enumerated restriction keeps the entire reference solution and makes
every remaining facility sparse at its distance to that solution. The
guarantee also holds for a reference solution of total cost zero. -/
theorem sparse_restriction (C F O : Finset X) (hOF : O ⊆ F)
    (t : ℕ) (ht : 0 < t) (near : X → X) (hnear : ∀ j, near j ∈ O)
    (hmin : ∀ j i, i ∈ O → dist j (near j) ≤ dist j i) :
    let r := fun j => dist j (near j)
    let opt := ∑ j ∈ C, (r j)^2
    ∃ w ∈ guesses (F.toList ×ˢ F.toList) t, O ⊆ restricted F w ∧
      ∀ i ∈ restricted F w, (2*r i/3)^2*(clientsNear C i (r i)).card ≤ opt/t := by
  classical
  let r := fun j => dist j (near j)
  let balls := fun i => clientsNear C i (r i)
  let opt := ∑ j ∈ C, (r j)^2
  let threshold := opt/(t:ℝ)
  let D := F.filter (fun i => threshold < (2*r i/3)^2*(balls i).card)
  have hc : 0 ≤ opt := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hthr : 0 ≤ threshold := div_nonneg hc (Nat.cast_nonneg _)
  have dpos (i) (hi : i ∈ D) : 0 < r i := by
    have hd := (Finset.mem_filter.mp hi).2
    by_contra! h
    have he : r i = 0 := le_antisymm h dist_nonneg
    simp [he] at hd
    exact (not_lt_of_ge hthr) hd
  obtain ⟨S, hS, covered, sep⟩ := packing r D dpos
  have cost_lower (i) (hi : i ∈ S) : threshold < ∑ j ∈ balls i, (r j)^2 := by
    refine ((Finset.mem_filter.mp (hS hi)).2).trans_le ?_
    calc
      (2*r i/3)^2*((balls i).card : ℝ) = ∑ _j ∈ balls i, (2*r i/3)^2 := by simp; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hdist := (Finset.mem_filter.mp hj).2
        have tri := (hmin i (near j) (hnear j)).trans (dist_triangle i j (near j))
        change dist i j < r i/3 at hdist
        change r i ≤ dist i j+r j at tri
        exact pow_le_pow_left₀ (by dsimp [r]; positivity) (by linarith) 2
  have disjoint : (↑S : Set X).PairwiseDisjoint balls := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro c hic hjc
    have a := (Finset.mem_filter.mp hic).2
    have b := (Finset.mem_filter.mp hjc).2
    change dist i c < r i/3 at a
    change dist j c < r j/3 at b
    have sp := sep i hi j hj hij
    have x := (le_max_left _ _).trans sp
    have y := (le_max_right _ _).trans sp
    have tr := dist_triangle i c j
    rw [dist_comm c j] at tr
    linarith [dist_nonneg (x := i) (y := j)]
  have total : (∑ i ∈ S, ∑ j ∈ balls i, (r j)^2) ≤ opt := by
    rw [← Finset.sum_biUnion disjoint]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨i,_,hh⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp hh).1
    · exact fun _ _ _ => sq_nonneg _
  have hcount : S.card ≤ t := by
    rcases S.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    have ch := (Finset.sum_lt_sum_of_nonempty hs cost_lower).trans_le total
    simp only [Finset.sum_const, nsmul_eq_mul] at ch
    change (S.card:ℝ)*(opt/(t:ℝ)) < opt at ch
    have htr : (0:ℝ) < t := by exact_mod_cast ht
    have hprod : (S.card:ℝ)*opt < opt*t := by
      apply (div_lt_iff₀ htr).mp
      simpa only [mul_div_assoc] using ch
    by_contra! bigger
    have bb : (t:ℝ) ≤ S.card := by exact_mod_cast bigger.le
    linarith only [mul_le_mul_of_nonneg_right bb hc, hprod]
  let w := S.toList.map (fun p => (p,near p))
  refine ⟨w, (mem_guesses _ _ _).mpr ⟨by simpa [w] using hcount, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact List.mem_product.mpr ⟨Finset.mem_toList.mpr ((Finset.mem_filter.mp (hS (Finset.mem_toList.mp hi))).1),
      Finset.mem_toList.mpr (hOF (hnear i))⟩
  · intro j hj
    refine Finset.mem_filter.mpr ⟨hOF hj, ?_⟩
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact hmin i j hj
  · intro i hi
    obtain ⟨hiF, keep⟩ := Finset.mem_filter.mp hi
    by_contra! dense
    obtain ⟨j,hj,hclose⟩ := covered i (Finset.mem_filter.mpr ⟨hiF,dense⟩)
    exact (not_le_of_gt hclose) (keep (j,near j) (List.mem_map.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩))

/-- The distance and cost of a reference center set are well defined for
every client, including clients at zero distance from a facility. -/
noncomputable def nearest (O : Finset X) (hO : O.Nonempty) (x : X) : X :=
  (O.exists_min_image (dist x) hO).choose

noncomputable def radius (O : Finset X) (hO : O.Nonempty) (x : X) : ℝ :=
  dist x (nearest O hO x)

noncomputable def squaredCost (C O : Finset X) (hO : O.Nonempty) : ℝ :=
  ∑ j ∈ C, (radius O hO j)^2

/-- Algorithm 6 enumerates at most (1+|F|²)^t choices and already includes
a restriction witnessing the sparsity conclusion for every nonempty O ⊆ F. -/
theorem enumerated_sparse_instance (C F O : Finset X) (hO : O.Nonempty)
    (hOF : O ⊆ F) (t : ℕ) (ht : 0 < t) :
    let ws := guesses (F.toList ×ˢ F.toList) t
    ws.length ≤ (1+F.card^2)^t ∧
    ∃ w ∈ ws, O ⊆ restricted F w ∧ ∀ i ∈ restricted F w,
      (2*radius O hO i/3)^2*(clientsNear C i (radius O hO i)).card ≤ squaredCost C O hO/t := by
  constructor
  · simpa only [List.length_product, Finset.length_toList, pow_two] using
      guesses_count (F.toList ×ˢ F.toList) t
  · exact sparse_restriction C F O hOF t ht (nearest O hO)
      (fun j => (O.exists_min_image (dist j) hO).choose_spec.1)
      (fun j => (O.exists_min_image (dist j) hO).choose_spec.2)

#print axioms enumerated_sparse_instance
end Geometry
end KMeansBudget
