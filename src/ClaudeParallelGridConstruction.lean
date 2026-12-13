import RandomizedInput
import Lean.Util.CollectAxioms

/-!
# An explicit grid construction with counted rounding work (Claude, 7 December 2026)

The randomized program `MetricInput.runWithBlocks` reads its restriction grids from
`MetricInput.budgetedGrids`, which is `Nonempty.some` of the existence theorem
`budgetedGrids_exist`.  Classical choice therefore selects the *whole* grid family, and
nothing beyond the fields of `MetricInput.BudgetedGrids` is known about the chosen value.

This file makes the grid construction explicit from the Stage A/B data onward and connects it
to the program.

* **Part 1 (work of the rounding operation).**  `countedRun`, `countedCloseBlock`,
  `countedCloseAll`, `countedRounded`, `countedPlan` and `countedOutputCounts` are the actual
  linked-rounding operations of the grid construction (GP.2–GP.4 endpoint rounding, used in
  Stage A by `normalizedPlan` and in Stage B by `outputCounts`) instrumented with an operation
  counter.  Each `*_fst` theorem proves that the first component *is* the project's own
  operation.  Each `*_le` theorem bounds the counter.  For the Stage B rounding of an actual
  restricted grid, `explicitStageBCounted` is the counted operation on that grid's data;
  `explicit_stageB_work` proves that its result is the grid's opening counts `explicitCounts`
  and bounds its counter by the explicit polynomial `stageBOps` in the number of clients and
  the size of the restriction, which does not depend on the accuracy.
  `MetricInput.explicit_stageB_work_encoded` restates the bound in the length of `I.encode`.
  `closeAll_onGrid` and `rounded_onGrid` are bit-size results: every coordinate produced by
  the rounding lies on the grid `(1/D)ℤ` of its input.

  Counting convention (a count of rational operations, **not** a binary machine-time bound).
  The Part 1 counts are RAM-model counts for an implementation that stores every intermediate
  point as an array: reading a coordinate is free, and one unit is charged for each rational
  addition, subtraction, negation, multiplication, `min`, and comparison.  Evaluating a stored
  quadratic costs `evalOps P = 2|linear| + 3|cross| + 2`; a pair move costs
  `moveOps P = 2·evalOps P + 10`; choosing a pair costs `selectOps S = 5|S| + 2`; the closing
  axis step costs `finishOps P S = 2·evalOps P + 3|S| + 6`.  The bit sizes of the evaluated
  objective values are not bounded here.

  **These counts do not describe the project's code as compiled.**  There `Point ι := ι → ℚ`
  is a function, and the compiled code of `shift`, `better`, `pairMove`, `run`, `finish`,
  `closeBlock` and `closeAll` takes the coordinate as an extra parameter.  Every coordinate
  read therefore re-executes the whole sequence of moves that produced the point, including
  the objective comparisons of every move.  Run in the interpreter on one block of `m`
  coordinates (the chain objective `chainObjective` below), the project's `closeAll` took
  4 ms, 29 ms, 0.39 s, 5.6 s and 87 s for `m = 2, …, 6`, and more than 5 minutes for `m = 7`
  (about ×15 per coordinate), i.e. time exponential in the block size, while the Part 1
  counts for these runs are 82, 115, 218, 266 and 414.  The `*_fst` theorems are equalities
  of functions and remain true; only the reading of the counters as the work of the compiled
  code is wrong.  Part 4 gives the materializing implementation `closeAllA` (proved equal to
  `closeAll`) whose counts include the tabulation and table-read costs of executable code.

* **Part 2 (explicit copy grid and connection to the program).**  `GridStageData` bundles the
  data whose existence `claude_stage_data` proves: an LP assignment `W`, a Stage A integral
  table `n` and Stage B client plans `p`, with exactly the conclusion of `claude_stage_data`.
  From such data, `explicitCounts` (Stage B opening counts), `explicitSlotRun` (copy slots and
  client witnesses), `PreparedRun.numbered` (used labels, numbered increasingly by `Fin`) and
  `explicitRun` are computable definitions.  `explicitSlotRun` computes the stars and the
  materialized Stage B table of Part 4 once, as data, and reads its counts from that table
  (`explicitCountsOfTable`); `explicitSlotRun_eq` proves that this is the run on
  `explicitCounts`, so the compiled grid run never executes the function-valued `closeAll`.
  These definitions compile to executable code, and
  `Classical.choice` occurs only in their erased proof arguments (which is why `#print axioms`
  still lists it for them).  `explicitGrid` proves that this run, with `lp := W`, is a
  `RestrictedGrid` (it is `noncomputable` only because the specification's `floor` field is the
  real cast of the rational `lpFloor`), and
  `MetricInput.explicitGrids` assembles a `MetricInput.BudgetedGrids`, the exact specification
  the program consumes.  `MetricInput.gridLaw_guarantee` proves the program's approximation
  and timeout guarantee for *every* grid family, so the explicit family can replace
  `budgetedGrids`.  `MetricInput.runWithGrids` is the program text with the grid family as a
  parameter; `runWithBlocks_eq_runWithGrids` is `rfl`.

* **Part 3 (explicit Stage A table).**  `settledTable` computes the Stage A integral table whose
  existence `joint_settlement` proves, and `settled_spec` proves the conclusion of
  `joint_settlement` for it.  It is the first link of the chain that would make the stage data
  explicit; the later links (`settled_budget`, `lp_settled`, `lp_raw_costs`, `claude_stage_a`,
  `claude_stage_data`) are not replicated here.

* **Part 4 (materializing Stage B rounding; placed before Part 2, which uses it).**
  `countedCloseAllA` runs the rounding on
  tabulated points: every intermediate point is a list of `(key, value)` pairs on a key list
  `L`, computed once per step; each step computes its step length once and tabulates the moved
  point.  `closeAllA_eq` proves that reading the result is the project's `closeAll`, so every
  theorem about `closeAll` transfers.  `countedCloseAllA_le` bounds its count, which includes
  the tabulations and charges `|L|+1` per table read.  For the Stage B counts,
  `outputCountsA_eq` and `countedOutputCountsA_le` give the same for `outputCounts`, and
  `explicitCountsA_eq`, `explicit_stageB_workA` and `MetricInput.explicit_stageB_workA_encoded`
  for the explicit grid, with the polynomial `stageBOpsA`.  The cost of building the inputs
  (the objective `stagePolynomial`, the sorted key list, and each read of the handed-off point
  `q`, charged one unit) is not counted.

The `run_cmd` blocks at the end check (1) that every listed result uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`, (2) that every definition claimed computable
has compiled code and is not marked `noncomputable`, and that the counted Stage B block rounding
evaluates on a small rational input to the expected integral output and count, and (3) that the
materializing rounding agrees with `closeAll` on the chain example for `m = 2, 3, 4`,
gives `closeAll`'s measured output at `m = 6`, and has integral outputs and counts within its
proved bound for `m = 6, 7, 10, 20` (outputs and counts only; the time is printed, not checked),
and (4) that the compiled code reachable from `explicitRun` reaches the materializing rounding
and none of the function-valued `closeAll`, `roundedCounts`, `outputCounts`, `run`, `pairMove`,
`better`, `finish`.

## Classical choice that remains after this step
1. `MetricInput.stagedGrids` chooses one `GridStageData` per hard restriction by
   `Nonempty.some` (via `MetricInput.stageInputs_nonempty`).  Inside that existence proof:
   `assignment_exists_rat` (the LP assignment `W`; any `W`, for example one decoded by
   `assignmentFromWord`, can be supplied instead: `MetricInput.stageData_exists`) and
   `claude_stage_data` (the Stage A table `n` and the Stage B plans `p`; its proof uses
   `choose rep` for client representatives, `choose Astar` for retained activations, and the
   existential witness of `joint_settlement`/`classify_plan`, for which Part 3 gives an
   explicit replacement that the chain does not use yet).
2. The unmodified program still uses `MetricInput.budgetedGrids` (choice over the whole family).
3. Propositional decisions `if hg : HardRestriction …` in the program and in
   `MetricInput.explicitGrids.count` use `Classical.propDecidable`; the predicate is decidable
   and only `count` of non-hard restrictions (never read) is affected.
4. The accuracy constants (`RandomAccuracy ε`, `FixedAccuracy ε`) are obtained from existence
   theorems in the statements that quantify over them; they depend only on `ε`.
-/

namespace KMeansGridWork
open KMeansLinkedGrid KMeansBundleClosing KMeansChordObjective KMeansStageA KMeansSignedGrid KMeansStageB
open scoped BigOperators

/-! ## Part 1. The counting convention and the counted rounding operations -/

/-- Rational operations to evaluate a stored quadratic at a point stored as an array (RAM model,
coordinate reads free): one multiplication and one addition per linear entry, two
multiplications and one addition per cross entry, and two additions to combine the constant,
linear and cross parts. -/
def evalOps {ι : Type*} (P : Quadratic ι) : ℕ := 2 * P.linear.length + 3 * P.cross.length + 2

/-- Choosing a pair: two comparisons per block coordinate for `movable`, at most three further
scans of the block for the two minima and the erase, and two emptiness tests. -/
def selectOps {ι : Type*} (S : Finset ι) : ℕ := 5 * S.card + 2

/-- One pair move: three operations for the left step, two for the right step, two coordinate
updates for each of the two candidate points, two evaluations and one comparison. -/
def moveOps {ι : Type*} (P : Quadratic ι) : ℕ := 2 * evalOps P + 10

/-- The closing axis step: `movable` and one minimum over the block, the two step lengths, one
coordinate update per candidate, two evaluations and one comparison. -/
def finishOps {ι : Type*} (P : Quadratic ι) (S : Finset ι) : ℕ := 2 * evalOps P + 3 * S.card + 6

/-- A uniform bound for one block contained in `F` (RAM model, points stored as arrays). -/
def blockOps {ι : Type*} (P : Quadratic ι) (F : Finset ι) : ℕ :=
  (F.card + 1) * (2 * evalOps P + 5 * F.card + 12)

/-- `KMeansLinkedGrid.run` with the operations charged to every step it executes, counted in the
RAM model for an implementation that stores each intermediate point as an array.  The
project's function-valued `run`, as compiled, re-evaluates coordinates through all earlier
moves and takes time exponential in the block size (module docstring); see `runA` for the
materializing implementation and its count. -/
def countedRun {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι) :
    ℕ → Point ι → Point ι × ℕ
  | 0, x => (x, 0)
  | n+1, x =>
    match choosePair (movable S u x) with
    | none => (x, selectOps S)
    | some (i, j) =>
      let r := countedRun P S u n (pairMove P u x i j)
      (r.1, selectOps S + moveOps P + r.2)

theorem countedRun_fst {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι)
    (n : ℕ) (x : Point ι) : (countedRun P S u n x).1 = run P S u n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases h : choosePair (movable S u x) with
    | none => simp only [countedRun, run, h]
    | some ij =>
      obtain ⟨i, j⟩ := ij
      simp only [countedRun, run, h, ih]

/-- RAM-model bound (array implementation); not a bound on the compiled `run`, whose work is
exponential in the block size (module docstring). -/
theorem countedRun_snd {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι)
    (n : ℕ) (x : Point ι) : (countedRun P S u n x).2 ≤ n * (selectOps S + moveOps P) := by
  induction n generalizing x with
  | zero => simp [countedRun]
  | succ n ih =>
    rw [Nat.add_mul, Nat.one_mul]
    cases h : choosePair (movable S u x) with
    | none =>
      simp only [countedRun, h]
      omega
    | some ij =>
      obtain ⟨i, j⟩ := ij
      simp only [countedRun, h]
      have step := ih (pairMove P u x i j)
      omega

/-- `openBlock` with its RAM-model counter (array implementation). -/
def countedOpenBlock {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u x : Point ι) :
    Point ι × ℕ :=
  countedRun P S u S.card x

/-- `closeBlock` with its RAM-model counter (array implementation). -/
def countedCloseBlock {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u x : Point ι) :
    Point ι × ℕ :=
  let r := countedOpenBlock P S u x
  (finish P S u r.1, r.2 + finishOps P S)

theorem countedOpenBlock_fst {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u x : Point ι) :
    (countedOpenBlock P S u x).1 = openBlock P S u x :=
  countedRun_fst P S u S.card x

theorem countedCloseBlock_fst {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u x : Point ι) :
    (countedCloseBlock P S u x).1 = closeBlock P S u x := by
  simp only [countedCloseBlock, closeBlock, countedOpenBlock_fst]

theorem countedOpenBlock_le {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (F S : Finset ι) (sub : S ⊆ F)
    (u x : Point ι) : (countedOpenBlock P S u x).2 ≤ blockOps P F := by
  have h := countedRun_snd P S u S.card x
  have hS : S.card ≤ F.card := Finset.card_le_card sub
  unfold selectOps moveOps at h
  unfold countedOpenBlock blockOps
  calc (countedRun P S u S.card x).2 ≤ S.card * (5 * S.card + 2 + (2 * evalOps P + 10)) := h
    _ ≤ F.card * (2 * evalOps P + 5 * F.card + 12) := Nat.mul_le_mul hS (by omega)
    _ ≤ (F.card + 1) * (2 * evalOps P + 5 * F.card + 12) := Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem countedCloseBlock_le {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (F S : Finset ι) (sub : S ⊆ F)
    (u x : Point ι) : (countedCloseBlock P S u x).2 ≤ blockOps P F := by
  have h := countedRun_snd P S u S.card x
  have hS : S.card ≤ F.card := Finset.card_le_card sub
  unfold selectOps moveOps at h
  unfold countedCloseBlock countedOpenBlock blockOps finishOps
  try dsimp only
  calc (countedRun P S u S.card x).2 + (2 * evalOps P + 3 * S.card + 6)
        ≤ S.card * (5 * S.card + 2 + (2 * evalOps P + 10)) + (2 * evalOps P + 3 * S.card + 6) :=
          Nat.add_le_add_right h _
    _ ≤ F.card * (2 * evalOps P + 5 * F.card + 12) + (2 * evalOps P + 5 * F.card + 12) :=
          Nat.add_le_add (Nat.mul_le_mul hS (by omega)) (by omega)
    _ = (F.card + 1) * (2 * evalOps P + 5 * F.card + 12) := by ring

/-- `closeAll` (the Stage B rounding over a list of blocks) with its RAM-model counter for an
array implementation.  This is not the work of the compiled `closeAll`, which is exponential
in the block size (module docstring); see `countedCloseAllA`. -/
def countedCloseAll {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) :
    List (Finset ι) → Point ι → Point ι × ℕ
  | [], x => (x, 0)
  | S :: tail, x =>
    let r := countedCloseBlock P S u x
    let t := countedCloseAll P u tail r.1
    (t.1, r.2 + t.2)

theorem countedCloseAll_fst {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι)
    (blocks : List (Finset ι)) (x : Point ι) :
    (countedCloseAll P u blocks x).1 = closeAll P u blocks x := by
  induction blocks generalizing x with
  | nil => rfl
  | cons S tail ih => simp only [countedCloseAll, closeAll, ih, countedCloseBlock_fst]

/-- RAM-model bound (array implementation); not a bound on the compiled `closeAll` (module
docstring).  `countedCloseAllA_le` is the bound for the materializing implementation. -/
theorem countedCloseAll_le {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (F : Finset ι) (u : Point ι)
    (blocks : List (Finset ι)) (inside : ∀ S ∈ blocks, S ⊆ F) (x : Point ι) :
    (countedCloseAll P u blocks x).2 ≤ blocks.length * blockOps P F := by
  revert x
  induction blocks with
  | nil => intro x; simp [countedCloseAll]
  | cons S tail ih =>
    intro x
    have h1 := countedCloseBlock_le P F S (inside S (by simp)) u x
    have h2 := ih (fun T hT => inside T (List.mem_cons_of_mem _ hT)) (countedCloseBlock P S u x).1
    simp only [countedCloseAll, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The three-block Stage A rounding `rounded` with its RAM-model counter (array implementation). -/
def countedRounded {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (A B N : Finset ι) (u x : Point ι) :
    Point ι × ℕ :=
  let a := countedCloseBlock P A u x
  let b := countedCloseBlock P B u a.1
  let c := countedOpenBlock P N u b.1
  (c.1, a.2 + b.2 + c.2)

theorem countedRounded_fst {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (A B N : Finset ι) (u x : Point ι) :
    (countedRounded P A B N u x).1 = rounded P A B N u x := by
  simp only [countedRounded, rounded, countedOpenBlock_fst, countedCloseBlock_fst]

theorem countedRounded_le {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (A B N : Finset ι) (u x : Point ι)
    (E : Finset ι) (hA : A ⊆ E) (hB : B ⊆ E) (hN : N ⊆ E) :
    (countedRounded P A B N u x).2 ≤ 3 * blockOps P E := by
  have h1 := countedCloseBlock_le P E A hA u x
  have h2 := countedCloseBlock_le P E B hB u (countedCloseBlock P A u x).1
  have h3 := countedOpenBlock_le P E N hN u (countedCloseBlock P B u (countedCloseBlock P A u x).1).1
  simp only [countedRounded]
  omega

/-- The Stage A linked rounding `normalizedPlan` of the signed star coordinates, with its RAM-model
counter (array implementation; not the work of the compiled function-valued code). -/
def countedPlan {ι : Type*} [LinearOrder ι] (E : Finset ι) (u q : Point ι) (b : Quadratic ι)
    (ts : List (Term ι)) : Point ι × ℕ :=
  countedRounded (aggregate (width (weight u) q) b ts) (plusSet E u) (freeSet E u) (minusSet E u)
    (width (weight u) q) (start (weight u) q)

theorem countedPlan_fst {ι : Type*} [LinearOrder ι] (E : Finset ι) (u q : Point ι) (b : Quadratic ι)
    (ts : List (Term ι)) : (countedPlan E u q b ts).1 = normalizedPlan E u q b ts := by
  unfold countedPlan normalizedPlan
  exact countedRounded_fst _ _ _ _ _ _

/-- RAM-model bound (array implementation) for the Stage A rounding. -/
theorem countedPlan_le {ι : Type*} [LinearOrder ι] (E : Finset ι) (u q : Point ι) (b : Quadratic ι)
    (ts : List (Term ι)) :
    (countedPlan E u q b ts).2 ≤ 3 * blockOps (aggregate (width (weight u) q) b ts) E :=
  countedRounded_le (aggregate (width (weight u) q) b ts) (plusSet E u) (freeSet E u) (minusSet E u)
    (width (weight u) q) (start (weight u) q) E (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)

/-! ### Sizes of the objectives that are evaluated -/

theorem square_linear_length {ι : Type*} (u a : Point ι) (c : ℚ) (l : List ι) :
    (square u a c l).linear.length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [square, ih]

theorem square_cross_length {ι : Type*} (u a : Point ι) (c : ℚ) (l : List ι) :
    (square u a c l).cross.length ≤ l.length ^ 2 := by
  induction l with
  | nil => simp [square]
  | cons i l ih =>
    simp only [square, List.length_append, List.length_map, List.length_cons]
    have e : (l.length + 1) ^ 2 = l.length ^ 2 + 2 * l.length + 1 := by ring
    omega

theorem aggregate_linear_length {ι : Type*} (u : Point ι) (base : Quadratic ι) (ts : List (Term ι)) :
    (aggregate u base ts).linear.length = base.linear.length + (ts.map (fun t => t.indices.length)).sum := by
  induction ts with
  | nil => simp [aggregate]
  | cons t ts ih =>
    simp only [aggregate, plus, scale, List.length_append, List.length_map, square_linear_length, ih,
      List.map_cons, List.sum_cons]
    omega

theorem aggregate_cross_length {ι : Type*} (u : Point ι) (base : Quadratic ι) (ts : List (Term ι)) :
    (aggregate u base ts).cross.length ≤
      base.cross.length + (ts.map (fun t => t.indices.length ^ 2)).sum := by
  induction ts with
  | nil => simp [aggregate]
  | cons t ts ih =>
    have hs := square_cross_length u t.coeff t.shift t.indices
    simp only [aggregate, plus, scale, List.length_append, List.length_map, List.map_cons, List.sum_cons]
    omega

/-- Evaluation cost of the Stage A chord objective in terms of the objective's own size. -/
theorem evalOps_aggregate {ι : Type*} (u : Point ι) (base : Quadratic ι) (ts : List (Term ι)) :
    evalOps (aggregate u base ts) ≤
      2 * (base.linear.length + (ts.map (fun t => t.indices.length)).sum) +
        3 * (base.cross.length + (ts.map (fun t => t.indices.length ^ 2)).sum) + 2 := by
  have h1 := aggregate_linear_length u base ts
  have h2 := aggregate_cross_length u base ts
  unfold evalOps
  omega

theorem model_sizes {ι κ : Type*} [LinearOrder ι] [DecidableEq κ] (F : Finset ι) (g : ℚ)
    (q price : Point ι) (p : Plan ι κ) :
    (model F g q price p).base.linear.length ≤ F.card ∧ (model F g q price p).base.cross.length ≤ 0 ∧
    ((model F g q price p).terms.map (fun t => t.indices.length)).sum ≤ F.card ∧
    ((model F g q price p).terms.map (fun t => t.indices.length ^ 2)).sum ≤ F.card ^ 2 := by
  cases p with
  | near H T v L ν =>
    have hA : (F.filter (· ∈ T)).card ≤ F.card := Finset.card_filter_le _ _
    have e1 : (model F g q price (Plan.near H T v L ν : Plan ι κ)).base.linear.length = (F.filter (· ∈ T)).card := by
      simp [model, affine, Finset.length_sort]
    have e2 : (model F g q price (Plan.near H T v L ν : Plan ι κ)).base.cross.length = 0 := by
      simp [model, affine]
    have e3 : ((model F g q price (Plan.near H T v L ν : Plan ι κ)).terms.map (fun t => t.indices.length)).sum =
        (F.filter (· ∈ T)).card := by
      simp [model, Finset.length_sort]
    have e4 : ((model F g q price (Plan.near H T v L ν : Plan ι κ)).terms.map (fun t => t.indices.length ^ 2)).sum =
        (F.filter (· ∈ T)).card ^ 2 := by
      simp [model, Finset.length_sort]
    rw [e1, e2, e3, e4]
    exact ⟨hA, le_refl 0, hA, Nat.pow_le_pow_left hA 2⟩
  | far G owner own need ceil =>
    have e2 : (model F g q price (Plan.far G owner own need ceil)).base.cross.length = 0 := by
      simp [model, affine]
    have e3 : ((model F g q price (Plan.far G owner own need ceil)).terms.map
        (fun t => t.indices.length)).sum = 0 := by
      simp [model]
    have e4 : ((model F g q price (Plan.far G owner own need ceil)).terms.map
        (fun t => t.indices.length ^ 2)).sum = 0 := by
      simp [model]
    have e1 : (model F g q price (Plan.far G owner own need ceil)).base.linear.length ≤ F.card := by
      by_cases h : own ∈ G
      · have e : (model F g q price (Plan.far G owner own need ceil)).base.linear.length =
            (F.filter (fun i => owner i = own)).card := by
          simp [model, affine, h, Finset.length_sort]
        rw [e]
        exact Finset.card_filter_le _ _
      · have e : (model F g q price (Plan.far G owner own need ceil)).base.linear.length = 0 := by
          simp [model, affine, h, Finset.length_sort]
        rw [e]
        exact Nat.zero_le _
    rw [e2, e3, e4]
    exact ⟨e1, le_refl 0, Nat.zero_le _, Nat.zero_le _⟩

theorem combine_sizes {ι J : Type*} [LinearOrder ι] [LinearOrder J] (m : J → Model ι) (l : List J)
    (bl bc bs bq : ℕ)
    (hm : ∀ j ∈ l, (m j).base.linear.length ≤ bl ∧ (m j).base.cross.length ≤ bc ∧
      ((m j).terms.map (fun t => t.indices.length)).sum ≤ bs ∧
      ((m j).terms.map (fun t => t.indices.length ^ 2)).sum ≤ bq) :
    (combine m l).base.linear.length ≤ l.length * bl ∧ (combine m l).base.cross.length ≤ l.length * bc ∧
    ((combine m l).terms.map (fun t => t.indices.length)).sum ≤ l.length * bs ∧
    ((combine m l).terms.map (fun t => t.indices.length ^ 2)).sum ≤ l.length * bq := by
  induction l with
  | nil => simp [combine]
  | cons j l ih =>
    obtain ⟨a1, a2, a3, a4⟩ := hm j (by simp)
    obtain ⟨b1, b2, b3, b4⟩ := ih (fun i hi => hm i (List.mem_cons_of_mem _ hi))
    simp only [combine, join, plus, List.length_append, List.map_append, List.sum_append, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- The Stage B objective has at most `2|C||F|` linear and `|C||F|²` cross entries. -/
theorem stagePolynomial_sizes {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]
    (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι) (price : J → Point ι) (p : J → Plan ι κ) :
    (stagePolynomial C F d q price p).linear.length ≤ C.card * (2 * F.card) ∧
    (stagePolynomial C F d q price p).cross.length ≤ C.card * F.card ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := combine_sizes (fun j => model F (1/(d:ℚ)) q (price j) (p j))
    (C.sort (· ≤ ·)) F.card 0 F.card (F.card ^ 2)
    (fun j _ => model_sizes F (1/(d:ℚ)) q (price j) (p j))
  rw [Finset.length_sort] at h1 h2 h3 h4
  constructor
  · simp only [stagePolynomial, stageModel, combined, aggregate_linear_length]
    calc _ ≤ C.card * F.card + C.card * F.card := Nat.add_le_add h1 h3
      _ = C.card * (2 * F.card) := by ring
  · simp only [stagePolynomial, stageModel, combined]
    refine (aggregate_cross_length _ _ _).trans ?_
    calc _ ≤ C.card * 0 + C.card * F.card ^ 2 := Nat.add_le_add h2 h4
      _ = C.card * F.card ^ 2 := by ring

/-- `outputCounts` (Stage B) with the RAM-model counter of its rounding for an array
implementation (not the work of the compiled function-valued code; see
`countedOutputCountsA`). -/
def countedOutputCounts {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]
    (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι) (price : J → Point ι) (p : J → Plan ι κ)
    (blocks : List (Finset ι)) : (ι → ℕ) × ℕ :=
  let r := countedCloseAll (stagePolynomial C F d q price p) (intervalWidth q) blocks (remainder q)
  (fun i => ⌊q i⌋₊ + if r.1 i = 1 then 1 else 0, r.2)

theorem countedOutputCounts_fst {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]
    (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι) (price : J → Point ι) (p : J → Plan ι κ)
    (blocks : List (Finset ι)) :
    (countedOutputCounts C F d q price p blocks).1 = outputCounts C F d q price p blocks := by
  simp only [countedOutputCounts, outputCounts, roundedCounts, countedCloseAll_fst]

/-- Explicit polynomial bound on the RAM-model Stage B rounding count for an array
implementation: `c` clients, `f` coordinates, `b` blocks.  `stageBOpsA` is the bound for the
materializing executable implementation. -/
def stageBOps (c f b : ℕ) : ℕ :=
  b * ((f + 1) * (2 * (2 * (c * (2 * f)) + 3 * (c * f ^ 2) + 2) + 5 * f + 12))

theorem stageBOps_mono {c c' f f' b b' : ℕ} (hc : c ≤ c') (hf : f ≤ f') (hb : b ≤ b') :
    stageBOps c f b ≤ stageBOps c' f' b' := by
  unfold stageBOps
  have h2 : c * (2 * f) ≤ c' * (2 * f') := Nat.mul_le_mul hc (by omega)
  have h3 : c * f ^ 2 ≤ c' * f' ^ 2 := Nat.mul_le_mul hc (Nat.pow_le_pow_left hf 2)
  exact Nat.mul_le_mul hb (Nat.mul_le_mul (by omega) (by omega))

/-- RAM-model bound (array implementation); `countedOutputCountsA_le` is the bound for the
materializing implementation. -/
theorem countedOutputCounts_le {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]
    (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι) (price : J → Point ι) (p : J → Plan ι κ)
    (blocks : List (Finset ι)) (inside : ∀ S ∈ blocks, S ⊆ F) :
    (countedOutputCounts C F d q price p blocks).2 ≤ stageBOps C.card F.card blocks.length := by
  obtain ⟨hl, hc⟩ := stagePolynomial_sizes C F d q price p
  have he : evalOps (stagePolynomial C F d q price p) ≤
      2 * (C.card * (2 * F.card)) + 3 * (C.card * F.card ^ 2) + 2 := by
    unfold evalOps
    omega
  have hw := countedCloseAll_le (stagePolynomial C F d q price p) F (intervalWidth q) blocks inside
    (remainder q)
  unfold blockOps at hw
  simp only [countedOutputCounts]
  unfold stageBOps
  calc _ ≤ blocks.length * ((F.card + 1) *
        (2 * evalOps (stagePolynomial C F d q price p) + 5 * F.card + 12)) := hw
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

/-! ### Bit sizes: the rounding never leaves the grid `(1/D)ℤ` of its input -/

/-- `v` is an integer multiple of `1/D`. -/
def OnGrid (D : ℕ) (v : ℚ) : Prop := ∃ z : ℤ, v * D = z

theorem onGrid_zero (D : ℕ) : OnGrid D 0 := ⟨0, by simp⟩

theorem onGrid_one (D : ℕ) : OnGrid D 1 := ⟨D, by rw [one_mul, Int.cast_natCast]⟩

theorem onGrid_nat (D n : ℕ) : OnGrid D (n : ℚ) :=
  ⟨(n : ℤ) * (D : ℤ), by rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]⟩

theorem onGrid_add {D : ℕ} {a b : ℚ} (ha : OnGrid D a) (hb : OnGrid D b) : OnGrid D (a + b) := by
  obtain ⟨za, ea⟩ := ha
  obtain ⟨zb, eb⟩ := hb
  exact ⟨za + zb, by rw [add_mul, ea, eb, Int.cast_add]⟩

theorem onGrid_neg {D : ℕ} {a : ℚ} (ha : OnGrid D a) : OnGrid D (-a) := by
  obtain ⟨za, ea⟩ := ha
  exact ⟨-za, by rw [neg_mul, ea, Int.cast_neg]⟩

theorem onGrid_sub {D : ℕ} {a b : ℚ} (ha : OnGrid D a) (hb : OnGrid D b) : OnGrid D (a - b) := by
  rw [sub_eq_add_neg]
  exact onGrid_add ha (onGrid_neg hb)

theorem onGrid_min {D : ℕ} {a b : ℚ} (ha : OnGrid D a) (hb : OnGrid D b) : OnGrid D (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem pairMove_onGrid {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u x : Point ι) (i j : ι) {D : ℕ}
    (hx : ∀ k, OnGrid D (x k)) (hu : ∀ k, OnGrid D (u k)) (k : ι) : OnGrid D (pairMove P u x i j k) := by
  have hl : OnGrid D (left u x i j) := onGrid_neg (onGrid_min (hx i) (onGrid_sub (hu j) (hx j)))
  have hr : OnGrid D (right u x i j) := onGrid_min (onGrid_sub (hu i) (hx i)) (hx j)
  have step : ∀ t, OnGrid D t → OnGrid D (shift x (dir i j) t k) := by
    intro t ht
    show OnGrid D (x k + t * dir i j k)
    unfold dir
    split_ifs
    · rw [mul_one]
      exact onGrid_add (hx k) ht
    · rw [mul_neg_one]
      exact onGrid_add (hx k) (onGrid_neg ht)
    · rw [mul_zero, add_zero]
      exact hx k
  unfold pairMove better
  split_ifs
  · exact step _ hl
  · exact step _ hr

theorem finish_onGrid {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u x : Point ι) {D : ℕ}
    (hx : ∀ k, OnGrid D (x k)) (hu : ∀ k, OnGrid D (u k)) (k : ι) : OnGrid D (finish P S u x k) := by
  have step : ∀ (a : ι) (t : ℚ), OnGrid D t → OnGrid D (shift x (axis a) t k) := by
    intro a t ht
    show OnGrid D (x k + t * axis a k)
    unfold axis
    split_ifs
    · rw [mul_one]
      exact onGrid_add (hx k) ht
    · rw [mul_zero, add_zero]
      exact hx k
  unfold finish
  split
  · try dsimp only
    unfold better
    split_ifs
    · exact step _ _ (onGrid_neg (hx _))
    · exact step _ _ (onGrid_sub (hu _) (hx _))
  · exact hx k

theorem run_onGrid {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι) {D : ℕ}
    (hu : ∀ k, OnGrid D (u k)) (n : ℕ) (x : Point ι) (hx : ∀ k, OnGrid D (x k)) :
    ∀ k, OnGrid D (run P S u n x k) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    cases h : choosePair (movable S u x) with
    | none => simpa only [run, h] using hx
    | some ij =>
      obtain ⟨i, j⟩ := ij
      simp only [run, h]
      exact ih _ (pairMove_onGrid P u x i j hx hu)

theorem closeBlock_onGrid {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι)
    {D : ℕ} (hu : ∀ k, OnGrid D (u k)) (x : Point ι) (hx : ∀ k, OnGrid D (x k)) :
    ∀ k, OnGrid D (closeBlock P S u x k) :=
  finish_onGrid P S u (openBlock P S u x) (run_onGrid P S u hu S.card x hx) hu

theorem closeAll_onGrid {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) {D : ℕ}
    (hu : ∀ k, OnGrid D (u k)) (blocks : List (Finset ι)) (x : Point ι) (hx : ∀ k, OnGrid D (x k)) :
    ∀ k, OnGrid D (closeAll P u blocks x k) := by
  induction blocks generalizing x with
  | nil => exact hx
  | cons S tail ih => exact ih _ (closeBlock_onGrid P S u hu x hx)

theorem rounded_onGrid {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (A B N : Finset ι) (u : Point ι)
    {D : ℕ} (hu : ∀ k, OnGrid D (u k)) (x : Point ι) (hx : ∀ k, OnGrid D (x k)) :
    ∀ k, OnGrid D (rounded P A B N u x k) :=
  run_onGrid P N u hu N.card _ (closeBlock_onGrid P B u hu _ (closeBlock_onGrid P A u hu x hx))

/-- Stage B: if every handed-off count lies on `(1/D)ℤ`, so does every coordinate produced by
the rounding, at every step (`closeAll` of any prefix of the blocks, `run` with any fuel). -/
theorem stageB_onGrid {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (blocks : List (Finset ι))
    (q : Point ι) {D : ℕ} (hq : ∀ i, OnGrid D (q i)) :
    ∀ k, OnGrid D (closeAll P (intervalWidth q) blocks (remainder q) k) := by
  apply closeAll_onGrid
  · intro k
    simp only [intervalWidth]
    split_ifs
    · exact onGrid_zero D
    · exact onGrid_one D
  · intro k
    exact onGrid_sub (hq k) (onGrid_nat D _)

end KMeansGridWork

/-! ## Part 4. A materializing implementation of the Stage B rounding

(Placed before Part 2 because the explicit copy grid of Part 2 computes its Stage B counts
through it.) -/

namespace KMeansGridWork
open KMeansLinkedGrid KMeansBundleClosing KMeansStageB
open scoped BigOperators

/-- The point `x` tabulated on the keys `L` (computed eagerly: a list of pairs). -/
def tabulate {ι : Type*} (L : List ι) (x : Point ι) : List (ι × ℚ) := L.map (fun k => (k, x k))

/-- Reading a tabulated point: the value of the first entry with key `k`, or `x₀ k` if there is
none.  A read scans at most `T.length` keys. -/
def readTab {ι : Type*} [LinearOrder ι] (x₀ : Point ι) : List (ι × ℚ) → ι → ℚ
  | [], k => x₀ k
  | (a, v) :: T, k => if k = a then v else readTab x₀ T k

theorem readTab_tabulate_mem {ι : Type*} [LinearOrder ι] (x₀ x : Point ι) (L : List ι) (k : ι)
    (hk : k ∈ L) : readTab x₀ (tabulate L x) k = x k := by
  induction L with
  | nil => exact absurd hk (by simp)
  | cons a L ih =>
    show (if k = a then x a else readTab x₀ (tabulate L x) k) = x k
    by_cases h : k = a
    · rw [if_pos h, h]
    · rw [if_neg h]
      exact ih ((List.mem_cons.mp hk).resolve_left h)

theorem readTab_tabulate_not_mem {ι : Type*} [LinearOrder ι] (x₀ x : Point ι) (L : List ι) (k : ι)
    (hk : k ∉ L) : readTab x₀ (tabulate L x) k = x₀ k := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    show (if k = a then x a else readTab x₀ (tabulate L x) k) = x₀ k
    rw [if_neg (fun h => hk (List.mem_cons.mpr (Or.inl h)))]
    exact ih (fun h => hk (List.mem_cons.mpr (Or.inr h)))

theorem readTab_tabulate {ι : Type*} [LinearOrder ι] (x₀ x : Point ι) (L : List ι)
    (out : ∀ k, k ∉ L → x k = x₀ k) : readTab x₀ (tabulate L x) = x := by
  funext k
  by_cases hk : k ∈ L
  · exact readTab_tabulate_mem x₀ x L k hk
  · rw [readTab_tabulate_not_mem x₀ x L k hk, out k hk]

theorem choosePair_mem {ι : Type*} [LinearOrder ι] (F : Finset ι) {i j : ι}
    (h : choosePair F = some (i, j)) : i ∈ F ∧ j ∈ F := by
  by_cases hF : F.Nonempty
  · by_cases hG : (F.erase (F.min' hF)).Nonempty
    · simp only [choosePair, dif_pos hF, dif_pos hG, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨F.min'_mem hF, Finset.mem_of_mem_erase ((F.erase (F.min' hF)).min'_mem hG)⟩
    · simp only [choosePair, dif_pos hF, dif_neg hG, reduceCtorEq] at h
  · simp only [choosePair, dif_neg hF, reduceCtorEq] at h

theorem better_eq_shift {ι : Type*} (P : Quadratic ι) (x d : Point ι) (l r : ℚ) :
    better P x d l r = shift x d (if P.eval (shift x d l) ≤ P.eval (shift x d r) then l else r) := by
  unfold better
  split_ifs <;> rfl

/-- Cost of one coordinate read of a point tabulated on `L`: at most `|L|` key comparisons and
one access. -/
def readOps {ι : Type*} (L : List ι) : ℕ := L.length + 1

/-- Evaluating `P` at a point whose coordinate reads cost `r` each (`evalOps P` arithmetic
operations and `|linear| + 2|cross|` reads). -/
def evalOpsA {ι : Type*} (P : Quadratic ι) (r : ℕ) : ℕ :=
  evalOps P + (P.linear.length + 2 * P.cross.length) * r

/-- A uniform charge for one step of the tabulated rounding on keys `L` (ρ = `readOps L`,
`s` = block size ≤ `|L|`).  A selection costs `s(3ρ+6)+2` (`movable`: three reads and two
comparisons per block coordinate plus the filter step; `choosePair`: `3s+2`).  A pair move
costs `6ρ+6` (the two step lengths and the comparison), two evaluations at shifted points
(each read of a shifted coordinate costs `ρ+4`: the read, at most two comparisons for the
direction, one multiplication, one addition), and the tabulation of the moved point,
`|L|(ρ+4)`.  The closing axis step costs at most `s(3ρ+4)+3ρ+4`, two evaluations and the
tabulation.  Each of these is at most `stepOpsA P L`. -/
def stepOpsA {ι : Type*} (P : Quadratic ι) (L : List ι) : ℕ :=
  2 * evalOpsA P (readOps L + 4) + L.length * (4 * readOps L + 10) + 6 * readOps L + 10

/-- The table after one pair move of the tabulated point `T` on the pair `(i, j)`: the step
length is computed once, then the moved point is tabulated on `L`. -/
def moveTab {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) (L : List ι) (x₀ : Point ι)
    (T : List (ι × ℚ)) (i j : ι) : List (ι × ℚ) :=
  let x := readTab x₀ T
  let l := left u x i j
  let r := right u x i j
  tabulate L (shift x (dir i j) (if P.eval (shift x (dir i j) l) ≤ P.eval (shift x (dir i j) r) then l else r))

theorem moveTab_read {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) (L : List ι)
    (x₀ : Point ι) (T : List (ι × ℚ)) (i j : ι) (hi : i ∈ L) (hj : j ∈ L)
    (hT : ∀ k, k ∉ L → readTab x₀ T k = x₀ k) :
    readTab x₀ (moveTab P u L x₀ T i j) = pairMove P u (readTab x₀ T) i j := by
  unfold moveTab pairMove
  dsimp only
  rw [better_eq_shift]
  apply readTab_tabulate
  intro k hk
  have hki : k ≠ i := fun e => hk (e ▸ hi)
  have hkj : k ≠ j := fun e => hk (e ▸ hj)
  simp only [shift, dir, if_neg hki, if_neg hkj, mul_zero, add_zero]
  exact hT k hk

theorem moveTab_out {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) (L : List ι)
    (x₀ : Point ι) (T : List (ι × ℚ)) (i j : ι) (k : ι) (hk : k ∉ L) :
    readTab x₀ (moveTab P u L x₀ T i j) k = x₀ k :=
  readTab_tabulate_not_mem x₀ _ L k hk

/-- The table after the closing axis step (`finish`) of the tabulated point `T`. -/
def finishTab {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι) (L : List ι)
    (x₀ : Point ι) (T : List (ι × ℚ)) : List (ι × ℚ) :=
  let x := readTab x₀ T
  if h : (movable S u x).Nonempty then
    let i := (movable S u x).min' h
    let l := -x i
    let r := u i - x i
    tabulate L (shift x (axis i) (if P.eval (shift x (axis i) l) ≤ P.eval (shift x (axis i) r) then l else r))
  else T

theorem finishTab_read {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι)
    (L : List ι) (x₀ : Point ι) (T : List (ι × ℚ)) (hS : ∀ k ∈ S, k ∈ L)
    (hT : ∀ k, k ∉ L → readTab x₀ T k = x₀ k) :
    readTab x₀ (finishTab P S u L x₀ T) = finish P S u (readTab x₀ T) := by
  unfold finishTab finish
  dsimp only
  by_cases h : (movable S u (readTab x₀ T)).Nonempty
  · rw [dif_pos h, dif_pos h, better_eq_shift]
    apply readTab_tabulate
    intro k hk
    have hi : (movable S u (readTab x₀ T)).min' h ∈ L :=
      hS _ (Finset.mem_filter.mp ((movable S u (readTab x₀ T)).min'_mem h)).1
    have hki : k ≠ (movable S u (readTab x₀ T)).min' h := fun e => hk (e ▸ hi)
    simp only [shift, axis, if_neg hki, mul_zero, add_zero]
    exact hT k hk
  · rw [dif_neg h, dif_neg h]

theorem finishTab_out {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι)
    (L : List ι) (x₀ : Point ι) (T : List (ι × ℚ)) (hT : ∀ k, k ∉ L → readTab x₀ T k = x₀ k)
    (k : ι) (hk : k ∉ L) : readTab x₀ (finishTab P S u L x₀ T) k = x₀ k := by
  unfold finishTab
  dsimp only
  by_cases h : (movable S u (readTab x₀ T)).Nonempty
  · rw [dif_pos h]
    exact readTab_tabulate_not_mem x₀ _ L k hk
  · rw [dif_neg h]
    exact hT k hk

/-- `run` on tabulated points, with its operation count: each step reads the current table,
selects the pair, and tabulates the moved point once (`moveTab`). -/
def runA {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι) (L : List ι)
    (x₀ : Point ι) : ℕ → List (ι × ℚ) → List (ι × ℚ) × ℕ
  | 0, T => (T, 0)
  | n+1, T =>
    match choosePair (movable S u (readTab x₀ T)) with
    | none => (T, stepOpsA P L)
    | some (i, j) =>
      let rest := runA P S u L x₀ n (moveTab P u L x₀ T i j)
      (rest.1, stepOpsA P L + rest.2)

theorem runA_spec {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι)
    (L : List ι) (x₀ : Point ι) (hS : ∀ k ∈ S, k ∈ L) (n : ℕ) (T : List (ι × ℚ))
    (hT : ∀ k, k ∉ L → readTab x₀ T k = x₀ k) :
    readTab x₀ (runA P S u L x₀ n T).1 = run P S u n (readTab x₀ T) ∧
      ∀ k, k ∉ L → readTab x₀ (runA P S u L x₀ n T).1 k = x₀ k := by
  induction n generalizing T with
  | zero => exact ⟨rfl, hT⟩
  | succ n ih =>
    cases h : choosePair (movable S u (readTab x₀ T)) with
    | none =>
      have e1 : runA P S u L x₀ (n+1) T = (T, stepOpsA P L) := by simp only [runA, h]
      have e2 : run P S u (n+1) (readTab x₀ T) = readTab x₀ T := by simp only [run, h]
      rw [e1, e2]
      exact ⟨rfl, hT⟩
    | some ij =>
      obtain ⟨i, j⟩ := ij
      obtain ⟨hi, hj⟩ := choosePair_mem _ h
      have hiL := hS i (Finset.mem_filter.mp hi).1
      have hjL := hS j (Finset.mem_filter.mp hj).1
      have e1 : runA P S u L x₀ (n+1) T = ((runA P S u L x₀ n (moveTab P u L x₀ T i j)).1,
          stepOpsA P L + (runA P S u L x₀ n (moveTab P u L x₀ T i j)).2) := by
        simp only [runA, h]
      have e2 : run P S u (n+1) (readTab x₀ T) = run P S u n (pairMove P u (readTab x₀ T) i j) := by
        simp only [run, h]
      rw [e1, e2, ← moveTab_read P u L x₀ T i j hiL hjL hT]
      exact ih (moveTab P u L x₀ T i j) (moveTab_out P u L x₀ T i j)

theorem runA_le {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι)
    (L : List ι) (x₀ : Point ι) (n : ℕ) (T : List (ι × ℚ)) :
    (runA P S u L x₀ n T).2 ≤ n * stepOpsA P L := by
  induction n generalizing T with
  | zero => simp [runA]
  | succ n ih =>
    rw [Nat.add_mul, Nat.one_mul]
    cases h : choosePair (movable S u (readTab x₀ T)) with
    | none =>
      have e1 : runA P S u L x₀ (n+1) T = (T, stepOpsA P L) := by simp only [runA, h]
      rw [e1]
      show stepOpsA P L ≤ n * stepOpsA P L + stepOpsA P L
      omega
    | some ij =>
      obtain ⟨i, j⟩ := ij
      have e1 : runA P S u L x₀ (n+1) T = ((runA P S u L x₀ n (moveTab P u L x₀ T i j)).1,
          stepOpsA P L + (runA P S u L x₀ n (moveTab P u L x₀ T i j)).2) := by
        simp only [runA, h]
      rw [e1]
      have step := ih (moveTab P u L x₀ T i j)
      show stepOpsA P L + (runA P S u L x₀ n (moveTab P u L x₀ T i j)).2 ≤ n * stepOpsA P L + stepOpsA P L
      omega

/-- `closeBlock` on tabulated points, with its operation count. -/
def closeBlockA {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι) (L : List ι)
    (x₀ : Point ι) (T : List (ι × ℚ)) : List (ι × ℚ) × ℕ :=
  let r := runA P S u L x₀ S.card T
  (finishTab P S u L x₀ r.1, r.2 + stepOpsA P L)

theorem closeBlockA_spec {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι)
    (L : List ι) (x₀ : Point ι) (hS : ∀ k ∈ S, k ∈ L) (T : List (ι × ℚ))
    (hT : ∀ k, k ∉ L → readTab x₀ T k = x₀ k) :
    readTab x₀ (closeBlockA P S u L x₀ T).1 = closeBlock P S u (readTab x₀ T) ∧
      ∀ k, k ∉ L → readTab x₀ (closeBlockA P S u L x₀ T).1 k = x₀ k := by
  obtain ⟨e1, e2⟩ := runA_spec P S u L x₀ hS S.card T hT
  refine ⟨?_, fun k hk => finishTab_out P S u L x₀ _ e2 k hk⟩
  show readTab x₀ (finishTab P S u L x₀ (runA P S u L x₀ S.card T).1) = finish P S u (run P S u S.card (readTab x₀ T))
  rw [finishTab_read P S u L x₀ _ hS e2, e1]

theorem closeBlockA_le {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (S : Finset ι) (u : Point ι)
    (L : List ι) (x₀ : Point ι) (hS : S.card ≤ L.length) (T : List (ι × ℚ)) :
    (closeBlockA P S u L x₀ T).2 ≤ (L.length + 1) * stepOpsA P L := by
  have h := runA_le P S u L x₀ S.card T
  have h2 : S.card * stepOpsA P L ≤ L.length * stepOpsA P L := Nat.mul_le_mul_right _ hS
  show (runA P S u L x₀ S.card T).2 + stepOpsA P L ≤ (L.length + 1) * stepOpsA P L
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `closeAll` on tabulated points, with its operation count. -/
def closeAllTab {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) (L : List ι) (x₀ : Point ι) :
    List (Finset ι) → List (ι × ℚ) → List (ι × ℚ) × ℕ
  | [], T => (T, 0)
  | S :: tail, T =>
    let r := closeBlockA P S u L x₀ T
    let t := closeAllTab P u L x₀ tail r.1
    (t.1, r.2 + t.2)

theorem closeAllTab_spec {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) (L : List ι)
    (x₀ : Point ι) (blocks : List (Finset ι)) (inside : ∀ S ∈ blocks, ∀ k ∈ S, k ∈ L)
    (T : List (ι × ℚ)) (hT : ∀ k, k ∉ L → readTab x₀ T k = x₀ k) :
    readTab x₀ (closeAllTab P u L x₀ blocks T).1 = closeAll P u blocks (readTab x₀ T) := by
  induction blocks generalizing T with
  | nil => rfl
  | cons S tail ih =>
    obtain ⟨e1, e2⟩ := closeBlockA_spec P S u L x₀ (inside S (List.mem_cons.mpr (Or.inl rfl))) T hT
    have rest := ih (fun S' hS' => inside S' (List.mem_cons.mpr (Or.inr hS'))) (closeBlockA P S u L x₀ T).1 e2
    simp only [closeAllTab, closeAll]
    rw [← e1]
    exact rest

theorem closeAllTab_le {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) (L : List ι)
    (x₀ : Point ι) (blocks : List (Finset ι)) (inside : ∀ S ∈ blocks, S.card ≤ L.length)
    (T : List (ι × ℚ)) :
    (closeAllTab P u L x₀ blocks T).2 ≤ blocks.length * ((L.length + 1) * stepOpsA P L) := by
  induction blocks generalizing T with
  | nil => simp [closeAllTab]
  | cons S tail ih =>
    have h1 := closeBlockA_le P S u L x₀ (inside S (List.mem_cons.mpr (Or.inl rfl))) T
    have h2 := ih (fun S' hS' => inside S' (List.mem_cons.mpr (Or.inr hS'))) (closeBlockA P S u L x₀ T).1
    show (closeBlockA P S u L x₀ T).2 + (closeAllTab P u L x₀ tail (closeBlockA P S u L x₀ T).1).2 ≤
      (tail.length + 1) * ((L.length + 1) * stepOpsA P L)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- One block on keys `L`: `|L|+1` steps, each charged `stepOpsA P L`. -/
def blockOpsA {ι : Type*} (P : Quadratic ι) (L : List ι) : ℕ := (L.length + 1) * stepOpsA P L

/-- The materializing Stage B rounding with its operation count: `u` and `x` are tabulated
once on `L` (one unit per input read), then every block is rounded on tables.  The first
component is the final table; read it with `readTab x`. -/
def countedCloseAllA {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) (L : List ι)
    (blocks : List (Finset ι)) (x : Point ι) : List (ι × ℚ) × ℕ :=
  let uT := tabulate L u
  let r := closeAllTab P (readTab u uT) L x blocks (tabulate L x)
  (r.1, 2 * L.length + r.2)

/-- The materializing Stage B rounding as a point.  (Each call recomputes the table, since the
compiler eta-expands function-valued definitions: to read many coordinates, bind
`(countedCloseAllA P u L blocks x).1` once and read it with `readTab x`.) -/
def closeAllA {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) (L : List ι)
    (blocks : List (Finset ι)) (x : Point ι) : Point ι :=
  readTab x (countedCloseAllA P u L blocks x).1

/-- The materializing rounding computes the project's `closeAll` whenever every block lies in
the key list `L`. -/
theorem closeAllA_eq {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) (L : List ι)
    (blocks : List (Finset ι)) (x : Point ι) (inside : ∀ S ∈ blocks, ∀ k ∈ S, k ∈ L) :
    closeAllA P u L blocks x = closeAll P u blocks x := by
  have hu : readTab u (tabulate L u) = u := readTab_tabulate u u L (fun _ _ => rfl)
  have hx : readTab x (tabulate L x) = x := readTab_tabulate x x L (fun _ _ => rfl)
  have spec := closeAllTab_spec P (readTab u (tabulate L u)) L x blocks inside (tabulate L x)
    (fun k hk => readTab_tabulate_not_mem x x L k hk)
  calc closeAllA P u L blocks x
      = readTab x (closeAllTab P (readTab u (tabulate L u)) L x blocks (tabulate L x)).1 := rfl
    _ = closeAll P (readTab u (tabulate L u)) blocks (readTab x (tabulate L x)) := spec
    _ = closeAll P u blocks x := by rw [hu, hx]

theorem card_le_length_of_sub {ι : Type*} [LinearOrder ι] (S : Finset ι) (L : List ι)
    (h : ∀ k ∈ S, k ∈ L) : S.card ≤ L.length :=
  (Finset.card_le_card (fun k hk => List.mem_toFinset.mpr (h k hk))).trans (List.toFinset_card_le L)

theorem countedCloseAllA_le {ι : Type*} [LinearOrder ι] (P : Quadratic ι) (u : Point ι) (L : List ι)
    (blocks : List (Finset ι)) (x : Point ι) (inside : ∀ S ∈ blocks, ∀ k ∈ S, k ∈ L) :
    (countedCloseAllA P u L blocks x).2 ≤ 2 * L.length + blocks.length * blockOpsA P L := by
  have h := closeAllTab_le P (readTab u (tabulate L u)) L x blocks
    (fun S hS => card_le_length_of_sub S L (inside S hS)) (tabulate L x)
  show 2 * L.length + (closeAllTab P (readTab u (tabulate L u)) L x blocks (tabulate L x)).2 ≤ _
  unfold blockOpsA
  omega

/-! ### Stage B on tables -/

/-- `outputCounts` computed by the materializing rounding on the keys `F.sort`, with the count. -/
def countedOutputCountsA {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]
    (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι) (price : J → Point ι) (p : J → Plan ι κ)
    (blocks : List (Finset ι)) : List (ι × ℚ) × ℕ :=
  countedCloseAllA (stagePolynomial C F d q price p) (intervalWidth q) (F.sort (· ≤ ·)) blocks (remainder q)

/-- The Stage B counts read from the materialized rounding. -/
def outputCountsA {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]
    (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι) (price : J → Point ι) (p : J → Plan ι κ)
    (blocks : List (Finset ι)) : ι → ℕ :=
  let y := readTab (remainder q) (countedOutputCountsA C F d q price p blocks).1
  fun i => ⌊q i⌋₊ + if y i = 1 then 1 else 0

theorem outputCountsA_eq {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]
    (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι) (price : J → Point ι) (p : J → Plan ι κ)
    (blocks : List (Finset ι)) (inside : ∀ S ∈ blocks, S ⊆ F) :
    outputCountsA C F d q price p blocks = outputCounts C F d q price p blocks := by
  have e := closeAllA_eq (stagePolynomial C F d q price p) (intervalWidth q) (F.sort (· ≤ ·)) blocks
    (remainder q) (fun S hS k hk => (Finset.mem_sort _).mpr (inside S hS hk))
  have e' : readTab (remainder q) (countedOutputCountsA C F d q price p blocks).1 =
      closeAll (stagePolynomial C F d q price p) (intervalWidth q) blocks (remainder q) := e
  unfold outputCountsA outputCounts roundedCounts
  rw [e']

/-- Explicit polynomial bound on the materializing Stage B rounding: `c` clients, `f`
coordinates, `b` blocks. -/
def stageBOpsA (c f b : ℕ) : ℕ :=
  2 * f + b * ((f + 1) * (2 * (2 * (c * (2 * f)) + 3 * (c * f ^ 2) + 2 +
    (c * (2 * f) + 2 * (c * f ^ 2)) * (f + 5)) + f * (4 * (f + 1) + 10) + 6 * (f + 1) + 10))

theorem stageBOpsA_mono {c c' f f' b b' : ℕ} (hc : c ≤ c') (hf : f ≤ f') (hb : b ≤ b') :
    stageBOpsA c f b ≤ stageBOpsA c' f' b' := by
  unfold stageBOpsA
  have h2 : c * (2 * f) ≤ c' * (2 * f') := Nat.mul_le_mul hc (by omega)
  have h3 : c * f ^ 2 ≤ c' * f' ^ 2 := Nat.mul_le_mul hc (Nat.pow_le_pow_left hf 2)
  have h4 : (c * (2 * f) + 2 * (c * f ^ 2)) * (f + 5) ≤ (c' * (2 * f') + 2 * (c' * f' ^ 2)) * (f' + 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : f * (4 * (f + 1) + 10) ≤ f' * (4 * (f' + 1) + 10) := Nat.mul_le_mul hf (by omega)
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul hb (Nat.mul_le_mul (by omega) (by omega)))

theorem countedOutputCountsA_le {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]
    (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι) (price : J → Point ι) (p : J → Plan ι κ)
    (blocks : List (Finset ι)) (inside : ∀ S ∈ blocks, S ⊆ F) :
    (countedOutputCountsA C F d q price p blocks).2 ≤ stageBOpsA C.card F.card blocks.length := by
  obtain ⟨hl, hc⟩ := stagePolynomial_sizes C F d q price p
  have h := countedCloseAllA_le (stagePolynomial C F d q price p) (intervalWidth q) (F.sort (· ≤ ·)) blocks
    (remainder q) (fun S hS k hk => (Finset.mem_sort _).mpr (inside S hS hk))
  rw [Finset.length_sort] at h
  unfold blockOpsA stepOpsA evalOpsA readOps at h
  rw [Finset.length_sort] at h
  have he : evalOps (stagePolynomial C F d q price p) ≤
      2 * (C.card * (2 * F.card)) + 3 * (C.card * F.card ^ 2) + 2 := by
    unfold evalOps
    omega
  have hr : ((stagePolynomial C F d q price p).linear.length + 2 * (stagePolynomial C F d q price p).cross.length) *
      (F.card + 1 + 4) ≤ (C.card * (2 * F.card) + 2 * (C.card * F.card ^ 2)) * (F.card + 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold countedOutputCountsA
  unfold stageBOpsA
  refine h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)) _)
  omega

/-- Stage B counts read from a materialized table `T` of the rounded residuals (computable;
`T` is an argument, so a caller that binds it once reads every count from the same table). -/
def countsFromTable {ι : Type*} [LinearOrder ι] (q : Point ι) (T : List (ι × ℚ)) : ι → ℕ :=
  fun i => ⌊q i⌋₊ + if readTab (remainder q) T i = 1 then 1 else 0

theorem outputCountsA_table {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]
    (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι) (price : J → Point ι) (p : J → Plan ι κ)
    (blocks : List (Finset ι)) :
    outputCountsA C F d q price p blocks = countsFromTable q (countedOutputCountsA C F d q price p blocks).1 :=
  rfl

end KMeansGridWork

/-! ## Part 2. Stage data, the explicit copy grid, and the program -/

namespace KMeansLP
open KMeansHistory KMeansLinkedGrid KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces
open KMeansClipHandoff KMeansGridEstimator KMeansStageB KMeansGridHandoff KMeansNearestPieces
open scoped BigOperators

section ExplicitStage
attribute [local instance] claudeLabelOrder
attribute [local instance high] claudeLabelDecEq

/-- Exactly the conclusion of `claude_stage_data`, as a predicate on a Stage A integral table
`n` and Stage B client plans `p` for the LP assignment `W`. -/
def GridStageFacts {X : Type} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ) (h : ℚ)
    (P : Parameters Δ h) (W : Assignment (fun (j:C) (i:G) => d j i) k)
    (n : KMeansStarPlan.Counts (KMeansStarPlan.Id (KMeansNearestPieces.Label X) X) X)
    (p : X → KMeansStageB.Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X)) : Prop :=
  let B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ
  let y := fun p : KMeansNearestPieces.Label X => heft p.2
  (∀ i ∈ pieces B.facilities B.owner none, n.opening (KMeansStarPlan.Id.direct i) ≤ Δ) ∧
  rawMass B.facilities B.reps B.owner Δ (fun i => n.opening (KMeansStarPlan.Id.direct i))
      (incomingCount (coordinates B.facilities B.reps B.owner) n.activation) ≤
    k-P.γ*(∑ s ∈ B.reps,deficit B.unit B.owner y s)+3/Δ ∧
  4*(∑ s ∈ B.reps,((incomingCount (coordinates B.facilities B.reps B.owner) n.activation s:ℚ)/Δ-
      (1+P.γ)*deficit B.unit B.owner y s)^2) ≤ P.γ*(∑ s ∈ B.reps,deficit B.unit B.owner y s) ∧
  (∀ j ∈ C, weightsValid (p j)) ∧
  (∀ j ∈ C, supplied B.facilities (blocks B.facilities B.reps B.owner) (1/(Δ:ℚ))
    (handoff B.facilities B.owner y Δ (fun i => n.opening (KMeansStarPlan.Id.direct i))
      (incomingCount (coordinates B.facilities B.reps B.owner) n.activation)) (fun i => (d j i.1)^2) (p j)) ∧
  (∑ j ∈ C,startClient B.facilities (1/(Δ:ℚ))
    (handoff B.facilities B.owner y Δ (fun i => n.opening (KMeansStarPlan.Id.direct i))
      (incomingCount (coordinates B.facilities B.reps B.owner) n.activation)) (fun i => (d j i.1)^2) (p j)) ≤
    (1+h)*∑ j ∈ C,max (fraction d C G k W j) (lpFloor d C G k W h)

/-- The data of one hard restriction that the explicit grid construction reads: the LP
assignment, the Stage A integral table and the Stage B client plans, with their guarantees. -/
structure GridStageData {X : Type} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ) (h : ℚ)
    (P : Parameters Δ h) where
  W : Assignment (fun (j:C) (i:G) => d j i) k
  n : KMeansStarPlan.Counts (KMeansStarPlan.Id (KMeansNearestPieces.Label X) X) X
  p : X → KMeansStageB.Plan (KMeansNearestPieces.Label X) (X ⊕ KMeansNearestPieces.Label X)
  facts : GridStageFacts d C G k Δ h P W n p

/-- Stage data exist for **every** LP assignment, in particular for one decoded from a
certificate word.  This is `claude_stage_data`. -/
theorem grid_stage_data_exists {X : Type} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ)
    (dp : 0<Δ) (even : Even Δ) (W : Assignment (fun (j:C) (i:G) => d j i) k) (h : ℚ) (hp : 0<h)
    (h1 : h<1) (P : Parameters Δ h) (separated : ∀ i j,d i j=0 → i=j) (hard : ¬(C ⊆ G ∧ C.card≤k))
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j)
    (tri : ∀ i j k,d i j≤d i k+d j k) :
    ∃ D : GridStageData d C G k Δ h P, D.W = W := by
  obtain ⟨n, p, facts⟩ := claude_stage_data d C G k Δ dp even W h hp h1 P separated hard diag sym nn tri
  exact ⟨⟨W, n, p, facts⟩, rfl⟩

end ExplicitStage
end KMeansLP

namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP KMeansInitialSlots KMeansPreparedGrid KMeansLinkedGrid KMeansStarPlan
open KMeansClipHandoff KMeansStageB KMeansGridHandoff KMeansGridEstimator KMeansGridPrecision
open KMeansGridInput KMeansPieces KMeansNearestPieces
open scoped BigOperators

/-! ### Used labels and a computable increasing numbering -/

/-- The labels occupied initially, together with the fallback label.  Same set as
`PreparedRun.usedLabels`, with an explicit decidable equality instead of the classical one. -/
def PreparedRun.usedLabelsC {F X : Type*} {Δ : ℕ} [DecidableEq F] (U : PreparedRun F X Δ) : Finset F :=
  insert U.fallback (U.initial.active.image Prod.fst)

theorem PreparedRun.usedLabelsC_eq {F X : Type*} {Δ : ℕ} [DecidableEq F] (U : PreparedRun F X Δ) :
    U.usedLabelsC = U.usedLabels := by
  ext a
  simp [PreparedRun.usedLabelsC, PreparedRun.usedLabels]

theorem PreparedRun.usedLabelsC_card {F X : Type*} {Δ : ℕ} [DecidableEq F] (U : PreparedRun F X Δ) :
    U.usedLabelsC.card ≤ U.initial.active.card + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

/-- The same run restricted to its used labels. -/
def PreparedRun.onUsedC {F X : Type*} {Δ : ℕ} [DecidableEq F] (U : PreparedRun F X Δ) :
    PreparedRun U.usedLabelsC X Δ :=
  U.finiteLabels U.usedLabelsC ⟨U.fallback, Finset.mem_insert_self _ _⟩
    (fun _ hu => Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hu))

/-- Computable increasing numbering of a finite set of labels (replaces `Fintype.equivFin`). -/
def rankEquiv {L : Type*} [LinearOrder L] (A : Finset L) : A ≃ Fin A.card :=
  (A.orderIsoOfFin rfl).symm.toEquiv

/-- Used labels, numbered increasingly by `Fin`. -/
def PreparedRun.numbered {F X : Type*} {Δ : ℕ} [LinearOrder F] [DecidableEq F] (U : PreparedRun F X Δ) :
    PreparedRun (Fin U.usedLabelsC.card) X Δ :=
  U.onUsedC.claudeRelabel (rankEquiv U.usedLabelsC)

theorem PreparedRun.numbered_active_card {F X : Type*} {Δ : ℕ} [LinearOrder F] [DecidableEq F]
    (U : PreparedRun F X Δ) :
    U.numbered.initial.active.card = U.initial.active.card := by
  show (U.onUsedC.initial.active.map (claudeCopyMap (rankEquiv U.usedLabelsC) Δ)).card = U.initial.active.card
  rw [Finset.card_map]
  exact restrict_card U.usedLabelsC U.initial.active
    (fun _ hu => Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hu))

theorem PreparedRun.numbered_cost {F X : Type*} {Δ : ℕ} [LinearOrder F] [DecidableEq F] [PseudoMetricSpace X]
    (U : PreparedRun F X Δ) (j : X) : U.numbered.initialCost j = U.initialCost j := by
  unfold PreparedRun.numbered
  rw [PreparedRun.claude_relabel_cost]
  exact PreparedRun.finite_cost U U.usedLabelsC _ _ j

/-! ### The explicit copy grid of one hard restriction -/

/-- The rational metric axioms used by the construction. -/
structure RationalMetric {X : Type*} (d : X → X → ℚ) : Prop where
  diag : ∀ i, d i i = 0
  sym : ∀ i j, d i j = d j i
  nn : ∀ i j, 0 ≤ d i j
  tri : ∀ i j k, d i j ≤ d i k + d j k
  separated : ∀ i j, d i j = 0 → i = j

section Explicit
attribute [local instance] KMeansLP.claudeLabelOrder
attribute [local instance high] KMeansLP.claudeLabelDecEq

/-- The fractional stars (GP.1–GP.8) of the LP assignment, as in `claude_restricted_grid_exists`. -/
abbrev explicitStars {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (C G : Finset X) (k : ℕ) (W : Assignment (fun (j:C) (i:G) => d j i) k) : Setup X :=
  prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ

/-- The facts about the stars that `claude_restricted_grid_exists` derives from the LP
assignment, together with the size of the star table. -/
theorem explicit_input_facts {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X]
    (d : X → X → ℚ) (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (W : Assignment (fun (j:C) (i:G) => d j i) k) :
    (∀ i ∈ (explicitStars E d C G k W).facilities,
        (explicitStars E d C G k W).owner i ∈ (explicitStars E d C G k W).reps.insertNone) ∧
    (∀ i ∈ (explicitStars E d C G k W).facilities, 0 ≤ KMeansPieces.heft i.2) ∧
    (∀ s ∈ (explicitStars E d C G k W).reps, 0 < KMeansClipHandoff.mass (explicitStars E d C G k W).facilities
        (explicitStars E d C G k W).owner (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) s) ∧
    (∀ s ∈ (explicitStars E d C G k W).reps, (1+E.grid.γ)*deficit (explicitStars E d C G k W).unit
        (explicitStars E d C G k W).owner (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) s ≤ 1/4) ∧
    (∀ i ∈ (explicitStars E d C G k W).facilities, i.1 ∈ G) ∧
    (explicitStars E d C G k W).facilities.Nonempty ∧
    0 ≤ lpFloor d C G k W E.error ∧
    (C.card:ℚ) * lpFloor d C G k W E.error ≤
      E.error * dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent ∧
    (explicitStars E d C G k W).facilities.card ≤ G.card * (C.card + 1) ∧
    (explicitStars E d C G k W).reps ⊆ C := by
  have hp : 0 < E.error := E.positive
  have cn := hard_nonempty C G k hard
  obtain ⟨opened, one, _⟩ := opening_data d C G k W cn
  have fl := floor_init d C G k W E.error hp hd.separated hard
  have dpos : 0 < E.grid.δ := E.grid.delta.1
  have pm : 0 < E.grid.M := lt_of_lt_of_le (div_pos (by norm_num) E.grid.delta.1) E.grid.length.1
  obtain ⟨geo, card, total, positive, _, reps, _, _⟩ := construct_with_geometry C G d (extendZero G W.opening)
    (lpFloor d C G k W E.error) E.grid.M E.grid.δ E.grid.γ (fun i hi => (opened i hi).1) one fl.1.le
    hd.diag hd.sym hd.nn hd.tri dpos (by linarith [E.grid.delta.2]) pm
  have pieceF := claude_piece_facts C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M
    E.grid.δ opened one
  have small : ∀ s ∈ (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).reps,
      (1+E.grid.γ)*deficit (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).unit
        (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).owner
        (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) s ≤ 1/4 := by
    intro s hs
    exact (mul_le_mul_of_nonneg_left (reps s hs).2.2.2 (by linarith [E.grid.boost.1])).trans E.grid.deficit
  have mpos : ∀ s ∈ (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).reps,
      0 < KMeansClipHandoff.mass
        (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).facilities
        (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).owner
        (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) s := by
    intro s hs
    have e : KMeansClipHandoff.mass
        (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).facilities
        (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).owner
        (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) s =
        1 - deficit (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).unit
          (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).owner
          (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) s := by
      unfold KMeansClipHandoff.mass
      rw [(reps s hs).1, (reps s hs).2.1]
      ring
    rw [e]
    have := (small s hs)
    have := (reps s hs).2.2.1
    have := E.grid.boost.1
    nlinarith
  have fne : (prepare C G d (extendZero G W.opening) (lpFloor d C G k W E.error) E.grid.M E.grid.δ).facilities.Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty] at empty
    rw [empty, Finset.sum_empty] at total
    linarith
  exact ⟨fun i _ => geo.maps i, fun i hi => (positive i hi).le, mpos, small, fun i hi => (pieceF i hi).1, fne,
    fl.1.le, fl.2, card, geo.reps_in⟩

theorem explicit_nonempty {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X]
    (d : X → X → ℚ) (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (W : Assignment (fun (j:C) (i:G) => d j i) k) : (explicitStars E d C G k W).facilities.Nonempty := by
  obtain ⟨_, _, _, _, _, fne, _⟩ := explicit_input_facts E d hd C G k hard W
  exact fne

/-- Stage B opening counts of the copy grid, as the project's function-valued `outputCounts`
(computable, but exponential in the block size when executed).  The grid run does not execute
it: `explicitSlotRun` reads the same counts from the materialized table (`explicitSlotRun_eq`,
`explicit_table_counts`). -/
def explicitCounts {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (C G : Finset X) (k : ℕ) (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    KMeansNearestPieces.Label X → ℕ :=
  outputCounts C (explicitStars E d C G k D.W).facilities (2^E.exponent)
    (handoff (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).owner
      (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) (2^E.exponent)
      (fun i => D.n.opening (KMeansStarPlan.Id.direct i))
      (incomingCount (coordinates (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).reps
        (explicitStars E d C G k D.W).owner) D.n.activation))
    (fun j i => (d j i.1)^2) D.p
    (blocks (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).reps
      (explicitStars E d C G k D.W).owner)

/-- The conclusion of `prepared_from_activations` for the explicit counts. -/
theorem explicit_prepared {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    (active (explicitStars E d C G k D.W).facilities (explicitCounts E d C G k D) (2^E.exponent)).card ≤
        k*2^E.exponent+3 ∧
    (∀ j ∈ C, witness (explicitStars E d C G k D.W).facilities (explicitCounts E d C G k D) (2^E.exponent)
        (fun i => (d j i.1)^2) ⊆
          active (explicitStars E d C G k D.W).facilities (explicitCounts E d C G k D) (2^E.exponent) ∧
      (witness (explicitStars E d C G k D.W).facilities (explicitCounts E d C G k D) (2^E.exponent)
        (fun i => (d j i.1)^2)).card = 2^E.exponent) ∧
    (∑ j ∈ C, (1/((2^E.exponent:ℕ):ℚ))*(∑ z ∈ witness (explicitStars E d C G k D.W).facilities
        (explicitCounts E d C G k D) (2^E.exponent) (fun i => (d j i.1)^2), (d j z.1.1)^2)) ≤
      (1+E.error)*∑ j ∈ C, max (fraction d C G k D.W j) (lpFloor d C G k D.W E.error) := by
  obtain ⟨maps, hy, mpos, small, _⟩ := explicit_input_facts E d hd C G k hard D.W
  obtain ⟨bound, raw, pen, weights, sup, budget⟩ := D.facts
  have h := prepared_from_activations C (explicitStars E d C G k D.W).facilities
    (explicitStars E d C G k D.W).reps (explicitStars E d C G k D.W).owner
    (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) (2^E.exponent) k (by positivity)
    E.even_grid (fun i => D.n.opening (KMeansStarPlan.Id.direct i))
    (incomingCount (coordinates (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).reps
      (explicitStars E d C G k D.W).owner) D.n.activation)
    (deficit (explicitStars E d C G k D.W).unit (explicitStars E d C G k D.W).owner
      (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2)) E.grid.γ
    (fun j i => (d j i.1)^2) D.p _ maps hy mpos bound raw small pen weights (fun _ _ _ _ => sq_nonneg _)
    sup budget
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- The Stage B rounding of the explicit grid by the materializing implementation, with its
operation count (computable).  The first component is the final table. -/
def explicitStageBCountedA {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (C G : Finset X) (k : ℕ) (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    List (KMeansNearestPieces.Label X × ℚ) × ℕ :=
  KMeansGridWork.countedOutputCountsA C (explicitStars E d C G k D.W).facilities (2^E.exponent)
    (handoff (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).owner
      (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) (2^E.exponent)
      (fun i => D.n.opening (KMeansStarPlan.Id.direct i))
      (incomingCount (coordinates (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).reps
        (explicitStars E d C G k D.W).owner) D.n.activation))
    (fun j i => (d j i.1)^2) D.p
    (blocks (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).reps
      (explicitStars E d C G k D.W).owner)

/-- The Stage B opening counts of the explicit grid read from the materializing rounding. -/
def explicitCountsA {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (C G : Finset X) (k : ℕ) (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    KMeansNearestPieces.Label X → ℕ :=
  KMeansGridWork.outputCountsA C (explicitStars E d C G k D.W).facilities (2^E.exponent)
    (handoff (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).owner
      (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) (2^E.exponent)
      (fun i => D.n.opening (KMeansStarPlan.Id.direct i))
      (incomingCount (coordinates (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).reps
        (explicitStars E d C G k D.W).owner) D.n.activation))
    (fun j i => (d j i.1)^2) D.p
    (blocks (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).reps
      (explicitStars E d C G k D.W).owner)

theorem explicitCountsA_eq {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    explicitCountsA E d C G k D = explicitCounts E d C G k D := by
  obtain ⟨maps, _⟩ := explicit_input_facts E d hd C G k hard D.W
  obtain ⟨inside, _⟩ := block_cover (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).reps
    (explicitStars E d C G k D.W).owner maps
  exact KMeansGridWork.outputCountsA_eq _ _ _ _ _ _ _ inside

/-- The Stage B opening counts read from a materialized Stage B table `T`, with the stars `B`
passed as data (computable). -/
def explicitCountsOfTable {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] {d : X → X → ℚ}
    {C G : Finset X} {k : ℕ} (D : GridStageData d C G k (2^E.exponent) E.error E.grid) (B : Setup X)
    (T : List (KMeansNearestPieces.Label X × ℚ)) : KMeansNearestPieces.Label X → ℕ :=
  KMeansGridWork.countsFromTable
    (handoff B.facilities B.owner (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) (2^E.exponent)
      (fun i => D.n.opening (KMeansStarPlan.Id.direct i))
      (incomingCount (coordinates B.facilities B.reps B.owner) D.n.activation)) T

/-- Read from the materialized Stage B table of the explicit grid, these are `explicitCounts`. -/
theorem explicit_table_counts {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    explicitCountsOfTable E D (explicitStars E d C G k D.W) (explicitStageBCountedA E d C G k D).1 =
      explicitCounts E d C G k D :=
  explicitCountsA_eq E d hd C G k hard D

theorem explicit_table_witness {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    ∀ j ∈ C, (witness (explicitStars E d C G k D.W).facilities
      (explicitCountsOfTable E D (explicitStars E d C G k D.W) (explicitStageBCountedA E d C G k D).1)
      (2^E.exponent) (fun i => (d j i.1)^2)).card = 2^E.exponent := by
  rw [explicit_table_counts E d hd C G k hard D]
  exact fun j hj => ((explicit_prepared E d hd C G k hard D).2.1 j hj).2

theorem runOfSlots_congr {F : Type*} [LinearOrder F] {X : Type*} (labels : Finset F) (site : F → X)
    (fallback : F) (C : Finset X) (ne : C.Nonempty) (d : X → X → ℚ) {n n' : F → ℕ} (Δ : ℕ) (h : n = n')
    (size : ∀ j ∈ C, (witness labels n Δ (fun i => (d j (site i))^2)).card = Δ)
    (size' : ∀ j ∈ C, (witness labels n' Δ (fun i => (d j (site i))^2)).card = Δ) :
    runOfSlots labels site fallback C ne d n Δ size = runOfSlots labels site fallback C ne d n' Δ size' := by
  subst h
  rfl

/-- Copy slots and client witnesses on the actual star labels (computable).  The stars `B` and the
materialized Stage B table `T` (the tabulated rounding `explicitStageBCountedA`, Part 4) are
computed once, as data, and the opening counts are read from `T`; by `explicitSlotRun_eq` this is
the run on `explicitCounts`. -/
def explicitSlotRun {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    PreparedRun (KMeansNearestPieces.Label X) X (2^E.exponent) :=
  let B := explicitStars E d C G k D.W
  let T := (explicitStageBCountedA E d C G k D).1
  runOfSlots B.facilities Prod.fst (B.facilities.min' (explicit_nonempty E d hd C G k hard D.W))
    C (hard_nonempty C G k hard) d (explicitCountsOfTable E D B T) (2^E.exponent)
    (explicit_table_witness E d hd C G k hard D)

/-- The run is the run of copy slots on the counts `explicitCounts`. -/
theorem explicitSlotRun_eq {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    explicitSlotRun E d hd C G k hard D =
      runOfSlots (explicitStars E d C G k D.W).facilities Prod.fst
        ((explicitStars E d C G k D.W).facilities.min' (explicit_nonempty E d hd C G k hard D.W))
        C (hard_nonempty C G k hard) d (explicitCounts E d C G k D) (2^E.exponent)
        (fun j hj => ((explicit_prepared E d hd C G k hard D).2.1 j hj).2) :=
  runOfSlots_congr _ _ _ _ _ _ _ (explicit_table_counts E d hd C G k hard D) _ _

/-- The run read by the program: used labels numbered by `Fin` (computable; it executes the
materializing Stage B rounding through `explicitSlotRun`). -/
def explicitRun {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    PreparedRun (Fin (explicitSlotRun E d hd C G k hard D).usedLabelsC.card) X (2^E.exponent) :=
  (explicitSlotRun E d hd C G k hard D).numbered

theorem explicit_used_sub {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    ∀ a ∈ (explicitSlotRun E d hd C G k hard D).usedLabelsC, a ∈ (explicitStars E d C G k D.W).facilities := by
  intro a ha
  rcases Finset.mem_insert.mp ha with h | h
  · rw [h]
    exact Finset.min'_mem _ (explicit_nonempty E d hd C G k hard D.W)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).1

/-- At most `kΔ+4` labels are used, the bound required by `MetricInput.BudgetedGrids`. -/
theorem explicit_count_bound {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    (explicitSlotRun E d hd C G k hard D).usedLabelsC.card ≤ k * 2^E.exponent + 4 := by
  have h1 := (explicitSlotRun E d hd C G k hard D).usedLabelsC_card
  have h2 : (explicitSlotRun E d hd C G k hard D).initial.active.card ≤ k * 2^E.exponent + 3 := by
    rw [explicitSlotRun_eq E d hd C G k hard D]
    exact (explicit_prepared E d hd C G k hard D).1
  omega

/-- The explicit run, with `lp := W`, satisfies the whole specification `RestrictedGrid`. -/
noncomputable def explicitGrid {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] [PseudoMetricSpace X]
    (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j) (hd : RationalMetric d)
    (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    RestrictedGrid (Fin (explicitSlotRun E d hd C G k hard D).usedLabelsC.card) X d C G k (2^E.exponent)
      E.error where
  run := explicitRun E d hd C G k hard D
  clients := rfl
  inside i := (explicit_input_facts E d hd C G k hard D.W).2.2.2.2.1 _
    (explicit_used_sub E d hd C G k hard D _ ((rankEquiv _).symm i).property)
  start := by
    show (explicitSlotRun E d hd C G k hard D).numbered.initial.active.card ≤ _
    rw [PreparedRun.numbered_active_card, explicitSlotRun_eq E d hd C G k hard D]
    exact (explicit_prepared E d hd C G k hard D).1
  lp := D.W
  floor := ((lpFloor d C G k D.W E.error : ℚ) : ℝ)
  floor_nonneg := by
    obtain ⟨_, _, _, _, _, _, fn, _⟩ := explicit_input_facts E d hd C G k hard D.W
    exact_mod_cast fn
  floor_bound := by
    obtain ⟨_, _, _, _, _, _, _, fb, _⟩ := explicit_input_facts E d hd C G k hard D.W
    change (C.card:ℝ)*((lpFloor d C G k D.W E.error : ℚ) : ℝ) ≤ (E.error:ℝ)*_
    exact_mod_cast fb
  grid := by
    have cost := (explicit_prepared E d hd C G k hard D).2.2
    have bill := runOfSlots_bill (explicitStars E d C G k D.W).facilities Prod.fst
      ((explicitStars E d C G k D.W).facilities.min' (explicit_nonempty E d hd C G k hard D.W)) C
      (hard_nonempty C G k hard) d metric (explicitCounts E d C G k D) (2^E.exponent)
      (fun j hj => ((explicit_prepared E d hd C G k hard D).2.1 j hj).2)
    change (∑ j ∈ C, (explicitSlotRun E d hd C G k hard D).numbered.initialCost j) ≤ _
    simp_rw [PreparedRun.numbered_cost]
    have lhs : (∑ j ∈ C, (explicitSlotRun E d hd C G k hard D).initialCost j) =
        ((∑ j ∈ C, (1/((2^E.exponent:ℕ):ℚ))*(∑ u ∈ witness (explicitStars E d C G k D.W).facilities
          (explicitCounts E d C G k D) (2^E.exponent) (fun i => (d j i.1)^2), (d j u.1.1)^2):ℚ):ℝ) := by
      rw [explicitSlotRun_eq E d hd C G k hard D]
      exact bill
    rw [lhs]
    have c2 := (Rat.cast_le (K:=ℝ)).mpr cost
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_max] at c2 ⊢
    exact c2

theorem explicitGrid_run {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] [PseudoMetricSpace X]
    (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j) (hd : RationalMetric d)
    (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    (explicitGrid E d metric hd C G k hard D).run = explicitRun E d hd C G k hard D ∧
      (explicitGrid E d metric hd C G k hard D).lp = D.W := ⟨rfl, rfl⟩

/-- The Stage B rounding of the explicit grid together with its RAM-model operation counter
for an array implementation (computable); its first component is `explicitCounts`.  The
counter is not the work of the compiled function-valued code, which is exponential in the
block size; `explicitStageBCountedA` is the materializing implementation with its count. -/
def explicitStageBCounted {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (C G : Finset X) (k : ℕ) (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    (KMeansNearestPieces.Label X → ℕ) × ℕ :=
  KMeansGridWork.countedOutputCounts C (explicitStars E d C G k D.W).facilities (2^E.exponent)
    (handoff (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).owner
      (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) (2^E.exponent)
      (fun i => D.n.opening (KMeansStarPlan.Id.direct i))
      (incomingCount (coordinates (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).reps
        (explicitStars E d C G k D.W).owner) D.n.activation))
    (fun j i => (d j i.1)^2) D.p
    (blocks (explicitStars E d C G k D.W).facilities (explicitStars E d C G k D.W).reps
      (explicitStars E d C G k D.W).owner)

/-- Work of the Stage B rounding inside the explicit grid: the counted operation computes the
very counts `explicitCounts`, and its RAM-model operation count (array implementation) is an
explicit polynomial in `|C|` and `|G|`, independent of the accuracy.  For the executable,
materializing implementation see `explicit_stageB_workA`. -/
theorem explicit_stageB_work {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    (explicitStageBCounted E d C G k D).1 = explicitCounts E d C G k D ∧
      (explicitStageBCounted E d C G k D).2 ≤
        KMeansGridWork.stageBOps C.card (G.card * (C.card + 1)) (C.card + G.card * (C.card + 1)) := by
  obtain ⟨maps, _, _, _, _, _, _, _, card, reps⟩ := explicit_input_facts E d hd C G k hard D.W
  unfold explicitStageBCounted
  set B := explicitStars E d C G k D.W with hB
  obtain ⟨inside, _⟩ := block_cover B.facilities B.reps B.owner maps
  refine ⟨KMeansGridWork.countedOutputCounts_fst _ _ _ _ _ _ _, ?_⟩
  have hlen : (blocks B.facilities B.reps B.owner).length =
      B.reps.card + (KMeansStarPlan.pieces B.facilities B.owner none).card := by
    simp [blocks, Finset.length_sort]
  have hrep : B.reps.card ≤ C.card := Finset.card_le_card reps
  have hpiece : (KMeansStarPlan.pieces B.facilities B.owner none).card ≤ B.facilities.card :=
    Finset.card_filter_le _ _
  have hb : (blocks B.facilities B.reps B.owner).length ≤ C.card + G.card * (C.card + 1) := by omega
  exact (KMeansGridWork.countedOutputCounts_le C B.facilities (2^E.exponent)
    (handoff B.facilities B.owner (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) (2^E.exponent)
      (fun i => D.n.opening (KMeansStarPlan.Id.direct i))
      (incomingCount (coordinates B.facilities B.reps B.owner) D.n.activation))
    (fun j i => (d j i.1)^2) D.p (blocks B.facilities B.reps B.owner) inside).trans
    (KMeansGridWork.stageBOps_mono le_rfl card hb)

end Explicit
end KMeansPhysicalCopies

namespace KMeansHistory
open KMeansBudget KMeansPhysicalCopies KMeansLP

universe v

theorem MetricInput.rationalMetric (I : MetricInput) : RationalMetric I.d where
  diag := I.diagonal
  sym := I.symmetry
  nn i j := by
    have h := I.triangle i j i
    rw [I.diagonal i, I.symmetry j i] at h
    linarith
  tri i j k := by
    have h := I.triangle i k j
    rw [I.symmetry k j] at h
    exact h
  separated := I.separated

theorem hardRestriction_hard {X : Type*} {C F : Finset X} {k : ℕ} {G : Finset X}
    (hg : HardRestriction C F k G) : ¬(C ⊆ G ∧ C.card ≤ k) := by
  obtain ⟨_, _, hard⟩ := hg
  exact hard

theorem hardRestriction_big {X : Type*} {C F : Finset X} {k : ℕ} {G : Finset X}
    (hg : HardRestriction C F k G) : k < G.card := by
  obtain ⟨_, big, _⟩ := hg
  exact big

section Explicit
attribute [local instance] KMeansLP.claudeLabelOrder
attribute [local instance high] KMeansLP.claudeLabelDecEq

/-- Stage data for every hard restriction of an input. -/
abbrev MetricInput.StageInputs {ε : ℝ} (I : MetricInput) (E : FixedAccuracy ε) :=
  ∀ G, HardRestriction I.clients I.facilities I.k G →
    GridStageData I.d I.clients G I.k (2^E.exponent) E.error E.grid

/-- The explicit grid family: every field the program reads is computed from the stage data by
the computable definitions above.  It meets the exact specification `BudgetedGrids`. -/
noncomputable def MetricInput.explicitGrids {ε : ℝ} (I : MetricInput) (E : FixedAccuracy ε)
    (data : I.StageInputs E) : I.BudgetedGrids E := by
  classical
  letI : MetricSpace (Fin I.n) := I.space
  let size (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G) :=
    (explicitSlotRun E I.d I.rationalMetric I.clients G I.k (hardRestriction_hard hg) (data G hg)).usedLabelsC.card
  let count (G : Finset (Fin I.n)) := if hg : HardRestriction I.clients I.facilities I.k G then size G hg else 0
  refine ⟨count, ?_, ?_⟩
  · intro G
    by_cases hg : HardRestriction I.clients I.facilities I.k G
    · rw [show count G = size G hg from dif_pos hg]
      exact explicit_count_bound E I.d I.rationalMetric I.clients G I.k (hardRestriction_hard hg) (data G hg)
    · rw [show count G = 0 from dif_neg hg]
      exact Nat.zero_le _
  · intro G hg
    change RestrictedGrid (Fin (count G)) _ _ _ _ _ _ _
    rw [show count G = size G hg from dif_pos hg]
    exact explicitGrid E I.d (fun _ _ => rfl) I.rationalMetric I.clients G I.k (hardRestriction_hard hg)
      (data G hg)

/-- Stage data with a prescribed LP assignment `W` (for example the one decoded by
`assignmentFromWord`). -/
theorem MetricInput.stageData_exists {ε : ℝ} (I : MetricInput) (E : FixedAccuracy ε) (G : Finset (Fin I.n))
    (hg : HardRestriction I.clients I.facilities I.k G)
    (W : Assignment (fun (j : I.clients) (i : G) => I.d j i) I.k) :
    ∃ D : GridStageData I.d I.clients G I.k (2^E.exponent) E.error E.grid, D.W = W := by
  have hd := I.rationalMetric
  exact grid_stage_data_exists I.d I.clients G I.k (2^E.exponent) (by positivity) E.even_grid W E.error
    E.positive (by exact_mod_cast E.small) E.grid hd.separated (hardRestriction_hard hg) hd.diag hd.sym
    hd.nn hd.tri

theorem MetricInput.stageInputs_nonempty {ε : ℝ} (I : MetricInput) (E : FixedAccuracy ε) :
    Nonempty (I.StageInputs E) := by
  refine ⟨fun G hg => Classical.choice ?_⟩
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (lt_trans I.positive (hardRestriction_big hg))
  obtain ⟨W⟩ := assignment_exists_rat (fun (j : I.clients) (i : G) => I.d j i) I.k I.positive (⟨f,hf⟩ : G)
  obtain ⟨D, _⟩ := I.stageData_exists E G hg W
  exact ⟨D⟩

/-- The RAM-model Stage B rounding count (array implementation) of the explicit grid of a hard
restriction is bounded by an explicit polynomial in the length `N` of the binary input,
independent of the accuracy.  For the executable, materializing implementation see
`MetricInput.explicit_stageB_workA_encoded`. -/
theorem MetricInput.explicit_stageB_work_encoded {ε : ℝ} (I : MetricInput) (E : FixedAccuracy ε)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)
    (D : GridStageData I.d I.clients G I.k (2^E.exponent) E.error E.grid) :
    (explicitStageBCounted E I.d I.clients G I.k D).2 ≤
      KMeansGridWork.stageBOps I.encode.length (I.encode.length * (I.encode.length + 1))
        (I.encode.length + I.encode.length * (I.encode.length + 1)) := by
  obtain ⟨_, w⟩ := explicit_stageB_work E I.d I.rationalMetric I.clients G I.k (hardRestriction_hard hg) D
  have hC : I.clients.card ≤ I.encode.length :=
    (show I.clients.card ≤ I.n by simpa using Finset.card_le_univ I.clients).trans I.dimension_length
  have hG : G.card ≤ I.encode.length :=
    (show G.card ≤ I.n by simpa using Finset.card_le_univ G).trans I.dimension_length
  have hGC : G.card * (I.clients.card + 1) ≤ I.encode.length * (I.encode.length + 1) :=
    Nat.mul_le_mul hG (by omega)
  have hb : I.clients.card + G.card * (I.clients.card + 1) ≤
      I.encode.length + I.encode.length * (I.encode.length + 1) := by omega
  exact w.trans (KMeansGridWork.stageBOps_mono hC hGC hb)

/-- The grid family with classical choice confined to one `GridStageData` per hard restriction. -/
noncomputable def MetricInput.stagedGrids {ε : ℝ} (I : MetricInput) (E : FixedAccuracy ε) :
    I.BudgetedGrids E :=
  I.explicitGrids E (I.stageInputs_nonempty E).some

end Explicit

/-! ### The program with a grid family as a parameter -/

/-- The finite law of the randomized program run with the grid family `grids`. -/
noncomputable def MetricInput.gridLaw {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε) (K : ℕ)
    (grids : I.BudgetedGrids A.plan) : Law (Option (Finset (Fin I.n))) :=
  letI : MetricSpace (Fin I.n) := I.space
  exactLaw A I.d (fun _ _ => rfl) I.clients I.facilities I.k (fun G => Fin (grids.count G)) grids.build
    (K * (queryList I.d I.facilities A.depth).length)

/-- The guarantee of `verified_randomized_kmeans` holds for **every** grid family meeting the
specification, given the numerical kernel certificate (`KReplay.verified_kernel`). -/
theorem MetricInput.gridLaw_guarantee (I : MetricInput) {ε : ℝ} (hp : 0 < ε)
    (boxes : KMeansKernel.remaining) (A : RandomAccuracy ε) (K : ℕ) (pay : 3 ≤ K * A.success)
    (grids : I.BudgetedGrids A.plan) :
    eventMass (I.gridLaw A K grids) Option.isNone ≤ 1/3 ∧
    ∀ w S, (w, some S) ∈ (I.gridLaw A K grids).atoms → S ⊆ I.facilities ∧ S.card = I.k ∧
      ∀ O ⊆ I.facilities, O.card = I.k → (rationalCost I.d I.clients S:ℝ) ≤
        (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ) := by
  letI : MetricSpace (Fin I.n) := I.space
  refine ⟨exact_timeout A I.d (fun _ _ => rfl) I.clients I.facilities I.k (fun G => Fin (grids.count G))
    grids.build hp boxes K pay, ?_⟩
  intro w S hit
  have guarantee O (sub : O ⊆ I.facilities) (card : O.card = I.k) :=
    exact_sound A I.d (fun _ _ => rfl) I.clients I.facilities I.k (fun G => Fin (grids.count G)) grids.build
      hp boxes _ w S hit O sub (Finset.card_pos.mp (card ▸ I.positive)) card
  obtain ⟨O, sub, card⟩ := Finset.exists_subset_card_eq I.capacity
  exact ⟨(guarantee O sub card).1, (guarantee O sub card).2.1, fun O sub card => (guarantee O sub card).2.2.2⟩

/-- The actual program (fair bits) is `gridLaw` at the classically chosen family. -/
theorem MetricInput.program_eq_gridLaw {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε) (K : ℕ) :
    @MetricInput.runWithBlocks _ Law lawMonad I (fun σ => @drawBlock σ Law lawMonad (fun _ => fairBit)) A K =
      I.gridLaw A K (I.budgetedGrids A.plan) :=
  I.fair_program A K

open scoped Classical in
/-- `restrictedWithBlocks` with the grid family as a parameter (same text). -/
noncomputable def MetricInput.restrictedWithGrids {ε : ℝ} {M : Type → Type v} [Monad M] (I : MetricInput)
    (draw : (σ : Type) → σ → Law σ → M σ) (A : RandomAccuracy ε) (grids : I.BudgetedGrids A.plan) (fuel : ℕ)
    (G : Finset (Fin I.n)) : M (Option (Finset (Fin I.n))) :=
  letI : MetricSpace (Fin I.n) := I.space
  letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
  if hg : HardRestriction I.clients I.facilities I.k G then
    let D := grids.build G hg
    let U := D.run
    let S := A.plan.schedule
    let b := S.threshold A.plan.error
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S b
    let L := dualValue U.clients G I.k (extendZero U.clients D.lp.α) (extendZero G D.lp.μ) D.lp.rent
    drawPlan (draw _ U.initial) P I.d U.clients G I.k (S.allowance A.plan.error) fuel A.threshold L
  else pure (some ∅)

/-- `runWithBlocks` with the grid family as a parameter (same text). -/
noncomputable def MetricInput.runWithGrids {ε : ℝ} {M : Type → Type v} [Monad M] (I : MetricInput)
    (draw : (σ : Type) → σ → Law σ → M σ) (A : RandomAccuracy ε) (K : ℕ) (grids : I.BudgetedGrids A.plan) :=
  let m := (queryList I.d I.facilities A.depth).length
  drawExact (I.restrictedWithGrids draw A grids (K*m)) I.d I.clients I.facilities I.k A.depth
    (A.plan.schedule.allowance A.plan.error)

/-- The program is literally `runWithGrids` at `budgetedGrids`. -/
theorem MetricInput.runWithBlocks_eq_runWithGrids {ε : ℝ} {M : Type → Type v} [Monad M] (I : MetricInput)
    (draw : (σ : Type) → σ → Law σ → M σ) (A : RandomAccuracy ε) (K : ℕ) :
    I.runWithBlocks draw A K = I.runWithGrids draw A K (I.budgetedGrids A.plan) := rfl

/-- With fair bits, `runWithGrids` is `gridLaw` for every grid family. -/
theorem MetricInput.fair_program_grids {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε) (K : ℕ)
    (grids : I.BudgetedGrids A.plan) :
    @MetricInput.runWithGrids _ Law lawMonad I (fun σ => @drawBlock σ Law lawMonad (fun _ => fairBit)) A K grids =
      I.gridLaw A K grids := by
  letI : MetricSpace (Fin I.n) := I.space
  let m := (queryList I.d I.facilities A.depth).length
  let funDraw := fun σ => @drawBlock σ Law lawMonad (fun _ => fairBit)
  have eq G : @MetricInput.restrictedWithGrids _ Law lawMonad I funDraw A grids (K*m) G =
      sampleRestriction A I.d (fun _ _ => rfl) I.clients I.facilities I.k (fun G => Fin (grids.count G))
        grids.build (K*m) G := by
    by_cases hg : HardRestriction I.clients I.facilities I.k G
    · rw [show funDraw = (fun σ => @blockLaw σ) from rfl]
      simp only [MetricInput.restrictedWithGrids, dif_pos hg]
      have witness := sampleRestriction_is_drawPlan A I.d (fun _ _ => rfl) I.clients I.facilities I.k
        (fun H => Fin (grids.count H)) grids.build G hg (K*m)
      dsimp only at witness
      simpa only using witness
    · simp only [MetricInput.restrictedWithGrids, sampleRestriction, dif_neg hg]
      rfl
  exact congrArg (fun draw => @drawExact Law lawMonad _ _ draw I.d I.clients I.facilities I.k
    A.depth (A.plan.schedule.allowance A.plan.error)) (funext eq)

/-- The block meter of the program holds for every grid family. -/
theorem MetricInput.tape_blocks_grids {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε) (K : ℕ)
    (grids : I.BudgetedGrids A.plan) (tape : ℕ → ℕ → Bool) :
    let m := (queryList I.d I.facilities A.depth).length
    usesAtMost (I.runWithGrids (fun _ => meteredBlock tape) A K grids) (m*((K*m)*A.plan.schedule.rounds)) := by
  letI : MetricSpace (Fin I.n) := I.space
  intro m
  apply drawExact_blocks
  intro G _
  by_cases hg : HardRestriction I.clients I.facilities I.k G
  · simp only [MetricInput.restrictedWithGrids, dif_pos hg]
    letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
    apply drawPlan_blocks
  · simp only [MetricInput.restrictedWithGrids, dif_neg hg]
    intro c
    change c ≤ c+_
    omega

/-- Main statement: replacing the classically chosen family `budgetedGrids` by the explicit
family built from stage data keeps the program's guarantee.  With `stagedGrids`, classical
choice is used only to pick the stage data. -/
theorem MetricInput.staged_program_guarantee (I : MetricInput) {ε : ℝ} (hp : 0 < ε)
    (boxes : KMeansKernel.remaining) (A : RandomAccuracy ε) (K : ℕ) (pay : 3 ≤ K * A.success) :
    let out := @MetricInput.runWithGrids _ Law lawMonad I (fun σ => @drawBlock σ Law lawMonad (fun _ => fairBit))
      A K (I.stagedGrids A.plan)
    eventMass out Option.isNone ≤ 1/3 ∧
    ∀ w S, (w, some S) ∈ out.atoms → S ⊆ I.facilities ∧ S.card = I.k ∧
      ∀ O ⊆ I.facilities, O.card = I.k → (rationalCost I.d I.clients S:ℝ) ≤
        (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ) := by
  intro out
  rw [show out = I.gridLaw A K (I.stagedGrids A.plan) from I.fair_program_grids A K _]
  exact I.gridLaw_guarantee hp boxes A K pay _

#print axioms KMeansGridWork.countedRun_fst
#print axioms KMeansGridWork.countedRun_snd
#print axioms KMeansGridWork.countedCloseAll_fst
#print axioms KMeansGridWork.countedCloseAll_le
#print axioms KMeansGridWork.countedPlan_fst
#print axioms KMeansGridWork.countedPlan_le
#print axioms KMeansGridWork.countedOutputCounts_fst
#print axioms KMeansGridWork.countedOutputCounts_le
#print axioms KMeansGridWork.stageB_onGrid
#print axioms KMeansGridWork.rounded_onGrid
#print axioms KMeansLP.grid_stage_data_exists
#print axioms KMeansPhysicalCopies.explicitRun
#print axioms KMeansPhysicalCopies.explicitStageBCounted
#print axioms KMeansPhysicalCopies.explicitGrid
#print axioms KMeansPhysicalCopies.explicitGrid_run
#print axioms KMeansPhysicalCopies.explicit_count_bound
#print axioms KMeansPhysicalCopies.explicit_stageB_work
#print axioms MetricInput.explicitGrids
#print axioms MetricInput.stageData_exists
#print axioms MetricInput.explicit_stageB_work_encoded
#print axioms MetricInput.gridLaw_guarantee
#print axioms MetricInput.runWithBlocks_eq_runWithGrids
#print axioms MetricInput.fair_program_grids
#print axioms MetricInput.tape_blocks_grids
#print axioms MetricInput.staged_program_guarantee
end KMeansHistory

/-! ## Part 3. An explicit Stage A table (first link of the stage-data chain)

`joint_settlement` (JointSettlement.lean) proves only that a Stage A integral table exists: its
proof takes the fractional coordinate from the existential of `classify_plan`.  `settledTable`
is that witness as a computable function of the Stage A objective.  The fractional coordinate
is the least movable one (`Finset.min'`; there is at most one, by `normalized_weighted`), and it
is settled by the cyclic-window rule `settle` (GP.16–GP.17).  `settled_spec` proves the full
conclusion of `joint_settlement` for this table; its proof copies those of `classify_plan` and
`joint_settlement`.

Not yet threaded through the chain: `settled_budget`, `lp_settled`, `lp_raw_costs`,
`claude_stage_a` and `claude_stage_data` still obtain their tables from the existential
`joint_settlement`, so the grid family of Part 2 does not use `settledTable`.
-/

namespace KMeansSignedGrid
open KMeansLinkedGrid KMeansStageA KMeansBundleClosing KMeansChordObjective
open scoped BigOperators

/-- `classify_plan` with the fractional coordinate chosen explicitly as the least movable one. -/
theorem classify_explicit {ι : Type*} [LinearOrder ι] (E : Finset ι) (u q : Point ι) (b : Quadratic ι)
    (ts : List (Term ι)) (nn : ∀ i ∈ E,0≤q i)
    (bok : ∀ S ∈ [plusSet E u,freeSet E u,minusSet E u],b.admissible S)
    (terms : ∀ t ∈ ts, 0≤t.weight ∧ t.indices.Nodup ∧ ∀ i ∈ t.indices,∀ j ∈ t.indices,0≤t.coeff i*t.coeff j) :
    let box := width (weight u) q
    let y := normalizedPlan E u q b ts
    let X := planned E u q b ts
    (aggregate box b ts).eval y ≤ (aggregate box b ts).eval (start (weight u) q) ∧
    (∀ i ∈ E, i ∉ movable (minusSet E u) box y → y i=0 ∨ y i=box i) ∧
    ∀ h : (movable (minusSet E u) box y).Nonempty,
      let e := (movable (minusSet E u) box y).min' h
      e ∈ minusSet E u ∧ 0<y e/weight u e ∧ y e/weight u e<1 ∧ y e=box e*(y e/weight u e) ∧
      X e=(⌊q e⌋₊:ℚ)+y e/weight u e ∧ box e=weight u e ∧
      ∀ i ∈ E,i≠e → y i=0 ∨ y i=box i := by
  let A := plusSet E u
  let B := freeSet E u
  let N := minusSet E u
  let β := weight u
  let box := width β q
  let y := normalizedPlan E u q b ts
  obtain ⟨ab,an,bn,all⟩ := partition E u
  have unit (i : ι) (hi : i ∈ A∪B) : β i=1 := by
    rcases Finset.mem_union.mp hi with p|z
    · exact if_neg (not_lt.mpr (show 0<u i from (Finset.mem_filter.mp p).2).le)
    · exact if_neg (not_lt.mpr (Finset.mem_filter.mp z).2.ge)
  obtain ⟨ends,_,_,one,fit,down⟩ := normalized_weighted b ts A B N β q ab an bn
    (fun i _ => weight_pos u i) unit (fun i hi => nn i (all ▸ hi)) bok terms
  change (movable N box y).card≤1 at one
  change fits N box y at fit
  have off (i : ι) (hi : i ∈ E) (out : i ∉ movable N box y) : y i=0 ∨ y i=box i := by
    by_cases closed : i ∈ A∪B
    · exact ends i closed
    · have hN : i ∈ N := (Finset.mem_union.mp (all.symm ▸ hi)).resolve_left closed
      obtain ⟨lo,up⟩ := fit i hN
      by_contra! h
      exact out (Finset.mem_filter.mpr ⟨hN,lt_of_le_of_ne lo h.1.symm,lt_of_le_of_ne up h.2⟩)
  refine ⟨down,off,?_⟩
  intro h
  let e := (movable N box y).min' h
  have he : e ∈ movable N box y := Finset.min'_mem _ h
  obtain ⟨inN,lo,hi⟩ := Finset.mem_filter.mp he
  have ep : 0<box e := lo.trans hi
  have eqw : box e=β e := by
    change β e*intervalWidth q e=β e
    unfold intervalWidth
    split
    · rename_i hq
      have zero : box e=0 := by change β e*(if q e=↑⌊q e⌋₊ then 0 else 1)=0; rw [if_pos hq,mul_zero]
      linarith
    · ring
  have pos := weight_pos u e
  refine ⟨inN,div_pos lo pos,(div_lt_one pos).mpr (hi.trans_eq eqw),?_,rfl,eqw,?_⟩
  · show y e = box e * (y e / β e)
    rw [eqw]
    exact (mul_div_cancel₀ (y e) pos.ne').symm
  · intro i hi different
    exact off i hi (fun mem => different (Finset.card_le_one.mp one i mem e he))

end KMeansSignedGrid

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansFrozenStageA KMeansSpecialStar KMeansChordObjective KMeansStageA KMeansSignedGrid
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
local notation "I" => Id ι κ

omit [LinearOrder ι] [LinearOrder κ] in
theorem flag_nonneg (x : I) : 0 ≤ flag x := by
  cases x <;> norm_num [flag]

/-- The Stage A table of `joint_settlement`, computed explicitly. -/
def settledTable (E : Finset I) (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (q : Point I) (c : ℚ) (lin : List (Marked κ (I × ℚ))) (ts : List (Marked κ (Term I))) : Counts I κ :=
  let D := targets S unit owner
  let u := signed S unit owner
  let box := width (weight u) q
  let y := normalizedPlan E u q (markedBase c lin) (ts.map Marked.item)
  if h : (movable (minusSet E u) box y).Nonempty then
    let e := (movable (minusSet E u) box y).min' h
    if hD : (D e).Nonempty then
      haveI : NeZero (D e).card := ⟨(Finset.card_pos.mpr hD).ne'⟩
      let ξ := y e / weight u e
      let z := settle ξ (frozen ξ c (atoms e box y (lin.map (freezeLinear (D e))) (ts.map (freezeSquare (D e)))))
      specialTable D (integralCount q y) e ⌊q e⌋₊
        (labelledWindow (D e) (window (D e).card (length ξ (D e).card z.1) z.2.1)) z.2.2
    else integralTable D (integralCount q y)
  else integralTable D (integralCount q y)

/-- The conclusion of `joint_settlement`, for the explicit table. -/
theorem settled_spec (E : Finset I) (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (q : Point I) (c : ℚ) (lin : List (Marked κ (I × ℚ))) (ts : List (Marked κ (Term I)))
    (nn : ∀ i ∈ E,0≤q i) (sub : ∀ e ∈ E,targets S unit owner e ⊆ S)
    (lsub : ∀ t ∈ lin,t.item.1 ∈ E) (ssub : ∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ E)
    (valid : ∀ t ∈ ts,0≤t.item.weight ∧ t.item.indices.Nodup ∧
      ∀ i ∈ t.item.indices,∀ j ∈ t.item.indices,0≤t.item.coeff i*t.item.coeff j) :
    let D := targets S unit owner
    let u := signed S unit owner
    let β := weight u
    let b := markedBase c lin
    let terms := ts.map Marked.item
    let X := planned E u q b terms
    let n := settledTable E S unit owner q c lin ts
    n.valid E D q ∧
      markedValue c lin ts (n.coordinate D β q) ≤ (aggregate (width β q) b terms).eval (start β q) ∧
      ((∀ i ∈ E,netCount S n.opening n.activation i=u i*X i) ∨ ∃ e ∈ E,
        netCount S n.opening n.activation e-u e*X e<2 ∧
        ∀ i ∈ E,i≠e → netCount S n.opening n.activation i=u i*X i) := by
  intro D u β b terms X n
  let box := width β q
  let y := normalizedPlan E u q b terms
  let a := integralCount q y
  have pos (i : I) := weight_pos u i
  have bok (A : Finset I) (_ : A ∈ [plusSet E u,freeSet E u,minusSet E u]) : b.admissible A := by
    intro i j w mem
    exact False.elim (List.not_mem_nil mem)
  have ok (t : Term I) (ht : t ∈ terms) : 0≤t.weight ∧ t.indices.Nodup ∧
      ∀ i ∈ t.indices,∀ j ∈ t.indices,0≤t.coeff i*t.coeff j := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact valid p hp
  obtain ⟨down,off,frac_spec⟩ := classify_explicit E u q b terms nn bok ok
  have whole (i : I) (hi : i ∈ E) (endpt : y i=0 ∨ y i=box i) :
      flag i*(a i:ℚ)-(∑ s ∈ S,(issued (D i) ∅ (a i) s:ℚ))=u i*X i := by
    rw [whole_net S unit owner i (a i) (sub i hi)]
    exact congrArg (u i*·) (integral_value β q y i (pos i) endpt)
  by_cases h : (movable (minusSet E u) box y).Nonempty
  · -- one fractional coordinate `e` of the negative-weight block remains
    obtain ⟨inN,ξlo,ξhi,frac,xfrac,eqw,fixed⟩ := frac_spec h
    let e := (movable (minusSet E u) box y).min' h
    let ξ := y e/β e
    obtain ⟨heE,sign⟩ := Finset.mem_filter.mp inN
    have nonempty : (D e).Nonempty := by
      by_contra empty
      have z := Finset.not_nonempty_iff_eq_empty.mp empty
      change flag e-((D e).card:ℚ)<0 at sign
      rw [z] at sign
      have f : 0≤flag e := flag_nonneg e
      simp at sign
      linarith
    letI : NeZero (D e).card := ⟨(Finset.card_pos.mpr nonempty).ne'⟩
    let linear := lin.map (freezeLinear (D e))
    let squares := ts.map (freezeSquare (D e))
    let m := ⌊q e⌋₊
    let z := settle ξ (frozen ξ c (atoms e box y linear squares))
    let W := labelledWindow (D e) (window (D e).card (length ξ (D e).card z.1) z.2.1)
    have hn : n = specialTable D a e m W z.2.2 := by
      show settledTable E S unit owner q c lin ts = _
      unfold settledTable
      try dsimp only
      rw [dif_pos h, dif_pos nonempty]
      try rfl
    rw [hn]
    have nd (s) (hs : s ∈ squares) : s.term.indices.Nodup := by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      exact (valid t ht).2.1
    have ends' (s) (hs : s ∈ squares) (i) (mem : i ∈ s.term.indices) (ne : i≠e) : y i=0 ∨ y i=box i := by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      exact fixed i (ssub t ht i mem) ne
    obtain ⟨cost,gap⟩ := settle_counts S unit owner e (sub e heE) box y m ξ c ξlo ξhi linear squares frac nd ends'
    have nonint (hq : q e=(m:ℚ)) : False := by
      have zero : box e=0 := by
        change β e*(if q e=↑⌊q e⌋₊ then 0 else 1)=0
        rw [if_pos hq,mul_zero]
      exact (pos e).ne' (eqw.symm.trans zero)
    let eval := fun (de : DecidableEq I) => @realized I de (D e).card _ e box y ξ c linear squares z.1 z.2.1 z.2.2
    have independence (de fd : DecidableEq I) : eval de=eval fd := congrArg eval (Subsingleton.elim de fd)
    refine ⟨special_valid E D a q e m W _ (labelledWindow_subset (D e) _)
      (upper_endpoint (q e) (nn e heE) nonint) (fun i hiE neq => integral_cap β q y i (nn i hiE) (fixed i hiE neq)),
      ?_,Or.inr ⟨e,heE,?_,?_⟩⟩
    · calc
        _ = markedValue c lin ts (fun mark => @update I (inferInstance : LinearOrder I).toDecidableEq e box y
              (indicator ξ (markChoice (D e) mark) z.1 z.2.1 z.2.2)) :=
          marked_congr E c lin ts _ _ lsub ssub (fun mark i hiE => special_coordinate D e β q y pos ξ z.1 z.2.1 z.2.2
            mark i (fixed i hiE) eqw)
        _ = _ := marked_realization (D e) c ξ e box y lin ts z.1 z.2.1 z.2.2
        _ ≤ _ := (independence _ _).le.trans cost
        _ ≤ _ := by
          change (aggregate box (base c (lin.map (freezeLinear (D e)))) ((ts.map (freezeSquare (D e))).map Square.term)).eval y ≤ _
          rw [frozen_base,frozen_terms]
          exact down
    · change flag e*(specialTable D a e m W z.2.2).opening e-(∑ s ∈ S,((specialTable D a e m W z.2.2).activation e s:ℚ))-u e*X e<2
      change X e=(m:ℚ)+ξ at xfrac
      simpa only [specialTable,if_pos rfl,ite_true,xfrac] using gap
    · intro i hiE ne
      change flag i*((specialTable D a e m W z.2.2).opening i:ℚ)-(∑ s ∈ S,((specialTable D a e m W z.2.2).activation i s:ℚ))=u i*X i
      simpa only [specialTable,if_neg ne] using whole i hiE (fixed i hiE ne)
  · -- every coordinate is at an endpoint: the integral table
    have hall (i : I) (hiE : i ∈ E) : y i=0 ∨ y i=box i := off i hiE (fun mem => h ⟨i,mem⟩)
    have hn : n = integralTable D a := by
      show settledTable E S unit owner q c lin ts = _
      unfold settledTable
      try dsimp only
      rw [dif_neg h]
      try rfl
    rw [hn]
    refine ⟨integral_valid E D a q (fun i hiE => integral_cap β q y i (nn i hiE) (hall i hiE)),?_,
      Or.inl (fun i hiE => whole i hiE (hall i hiE))⟩
    calc
      _ = markedValue c lin ts (fun _ => y) :=
        marked_congr E c lin ts _ _ lsub ssub (fun m i hiE => integral_coordinate D β q y (pos i) (hall i hiE) m)
      _ = _ := whole_value c lin ts box y (fun t ht i hi' => hall i (ssub t ht i hi'))
      _ ≤ _ := down

end KMeansStarPlan

#print axioms KMeansSignedGrid.classify_explicit
#print axioms KMeansStarPlan.settledTable
#print axioms KMeansStarPlan.settled_spec

/-! ## Part 4 (continued). Work of the materializing Stage B rounding of the explicit grid -/

namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP KMeansInitialSlots KMeansPreparedGrid KMeansLinkedGrid KMeansStarPlan
open KMeansClipHandoff KMeansStageB KMeansGridHandoff KMeansGridEstimator KMeansGridPrecision
open KMeansGridInput KMeansPieces KMeansNearestPieces
open scoped BigOperators

section ExplicitTabulated
attribute [local instance] KMeansLP.claudeLabelOrder
attribute [local instance high] KMeansLP.claudeLabelDecEq

/-- Work of the Stage B rounding that `explicitSlotRun` executes: the materializing rounding's
count is an explicit polynomial in `|C|` and `|G|`, independent of the accuracy. -/
theorem explicit_stageB_workA {ε : ℝ} (E : FixedAccuracy ε) {X : Type} [LinearOrder X] (d : X → X → ℚ)
    (hd : RationalMetric d) (C G : Finset X) (k : ℕ) (hard : ¬(C ⊆ G ∧ C.card ≤ k))
    (D : GridStageData d C G k (2^E.exponent) E.error E.grid) :
    (explicitStageBCountedA E d C G k D).2 ≤
      KMeansGridWork.stageBOpsA C.card (G.card * (C.card + 1)) (C.card + G.card * (C.card + 1)) := by
  obtain ⟨maps, _, _, _, _, _, _, _, card, reps⟩ := explicit_input_facts E d hd C G k hard D.W
  unfold explicitStageBCountedA
  set B := explicitStars E d C G k D.W with hB
  obtain ⟨inside, _⟩ := block_cover B.facilities B.reps B.owner maps
  have hlen : (blocks B.facilities B.reps B.owner).length =
      B.reps.card + (KMeansStarPlan.pieces B.facilities B.owner none).card := by
    simp [blocks, Finset.length_sort]
  have hrep : B.reps.card ≤ C.card := Finset.card_le_card reps
  have hpiece : (KMeansStarPlan.pieces B.facilities B.owner none).card ≤ B.facilities.card :=
    Finset.card_filter_le _ _
  have hb : (blocks B.facilities B.reps B.owner).length ≤ C.card + G.card * (C.card + 1) := by omega
  exact (KMeansGridWork.countedOutputCountsA_le C B.facilities (2^E.exponent)
    (handoff B.facilities B.owner (fun p : KMeansNearestPieces.Label X => KMeansPieces.heft p.2) (2^E.exponent)
      (fun i => D.n.opening (KMeansStarPlan.Id.direct i))
      (incomingCount (coordinates B.facilities B.reps B.owner) D.n.activation))
    (fun j i => (d j i.1)^2) D.p (blocks B.facilities B.reps B.owner) inside).trans
    (KMeansGridWork.stageBOpsA_mono le_rfl card hb)

end ExplicitTabulated
end KMeansPhysicalCopies

namespace KMeansHistory
open KMeansBudget KMeansPhysicalCopies KMeansLP

section ExplicitTabulated
attribute [local instance] KMeansLP.claudeLabelOrder
attribute [local instance high] KMeansLP.claudeLabelDecEq

/-- The count of the materializing Stage B rounding of the explicit grid of a hard restriction is
bounded by an explicit polynomial in the length `N` of the binary input, independent of the
accuracy. -/
theorem MetricInput.explicit_stageB_workA_encoded {ε : ℝ} (I : MetricInput) (E : FixedAccuracy ε)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)
    (D : GridStageData I.d I.clients G I.k (2^E.exponent) E.error E.grid) :
    (explicitStageBCountedA E I.d I.clients G I.k D).2 ≤
      KMeansGridWork.stageBOpsA I.encode.length (I.encode.length * (I.encode.length + 1))
        (I.encode.length + I.encode.length * (I.encode.length + 1)) := by
  have w := explicit_stageB_workA E I.d I.rationalMetric I.clients G I.k (hardRestriction_hard hg) D
  have hC : I.clients.card ≤ I.encode.length :=
    (show I.clients.card ≤ I.n by simpa using Finset.card_le_univ I.clients).trans I.dimension_length
  have hG : G.card ≤ I.encode.length :=
    (show G.card ≤ I.n by simpa using Finset.card_le_univ G).trans I.dimension_length
  have hGC : G.card * (I.clients.card + 1) ≤ I.encode.length * (I.encode.length + 1) :=
    Nat.mul_le_mul hG (by omega)
  have hb : I.clients.card + G.card * (I.clients.card + 1) ≤
      I.encode.length + I.encode.length * (I.encode.length + 1) := by omega
  exact w.trans (KMeansGridWork.stageBOpsA_mono hC hGC hb)

end ExplicitTabulated
end KMeansHistory

/-! ### Execution check of the materializing rounding on the chain example -/

namespace KMeansGridWork
open KMeansLinkedGrid KMeansBundleClosing

/-- The chain objective on `m` coordinates: linear weights `i+1`, cross terms
`(i, i+1)`. -/
def chainObjective (m : ℕ) : Quadratic (Fin m) :=
  ⟨0, (List.finRange m).map (fun i => (i, ((i.val : ℚ) + 1))),
    (List.finRange m).flatMap (fun i => (List.finRange m).filterMap
      (fun j => if i.val + 1 = j.val then some (i, j, (1:ℚ)) else none))⟩

/-- Handed-off counts with fractional part `1/2` on every coordinate. -/
def halfCounts (m : ℕ) : Fin m → ℚ := fun i => (i.val : ℚ) + 1/2

/-- The materialized rounding of one block of `m` coordinates, read at every coordinate, and its
operation count. -/
def tabulatedRun (m : ℕ) : List ℚ × ℕ :=
  let r := countedCloseAllA (chainObjective m) (intervalWidth (halfCounts m)) (List.finRange m)
    [Finset.univ] (remainder (halfCounts m))
  ((List.finRange m).map (readTab (remainder (halfCounts m)) r.1), r.2)

end KMeansGridWork

#print axioms KMeansGridWork.closeAllA_eq
#print axioms KMeansGridWork.countedCloseAllA_le
#print axioms KMeansGridWork.outputCountsA_eq
#print axioms KMeansGridWork.countedOutputCountsA_le
#print axioms KMeansPhysicalCopies.explicitStageBCountedA
#print axioms KMeansPhysicalCopies.explicitCountsA_eq
#print axioms KMeansPhysicalCopies.explicit_stageB_workA
#print axioms KMeansHistory.MetricInput.explicit_stageB_workA_encoded


open Lean Elab Command in
run_cmd do
  for n in [`KMeansGridWork.countedRun_fst, `KMeansGridWork.countedRun_snd,
      `KMeansGridWork.countedCloseAll_fst, `KMeansGridWork.countedCloseAll_le,
      `KMeansGridWork.countedPlan_fst, `KMeansGridWork.countedPlan_le,
      `KMeansGridWork.countedOutputCounts_fst, `KMeansGridWork.countedOutputCounts_le,
      `KMeansGridWork.stageB_onGrid, `KMeansGridWork.rounded_onGrid, `KMeansLP.grid_stage_data_exists,
      `KMeansPhysicalCopies.explicitRun, `KMeansPhysicalCopies.explicitGrid,
      `KMeansPhysicalCopies.explicitGrid_run, `KMeansPhysicalCopies.explicit_count_bound,
      `KMeansPhysicalCopies.explicit_stageB_work, `KMeansHistory.MetricInput.explicitGrids,
      `KMeansHistory.MetricInput.stageData_exists, `KMeansHistory.MetricInput.explicit_stageB_work_encoded,
      `KMeansHistory.MetricInput.gridLaw_guarantee,
      `KMeansHistory.MetricInput.runWithBlocks_eq_runWithGrids, `KMeansHistory.MetricInput.fair_program_grids,
      `KMeansHistory.MetricInput.tape_blocks_grids, `KMeansHistory.MetricInput.staged_program_guarantee,
      `KMeansPhysicalCopies.explicitStageBCounted, `KMeansSignedGrid.classify_explicit,
      `KMeansStarPlan.settledTable, `KMeansStarPlan.settled_spec,
      `KMeansGridWork.closeAllA_eq, `KMeansGridWork.countedCloseAllA_le,
      `KMeansGridWork.outputCountsA_eq, `KMeansGridWork.countedOutputCountsA_le,
      `KMeansPhysicalCopies.explicitStageBCountedA, `KMeansPhysicalCopies.explicitCountsA_eq,
      `KMeansPhysicalCopies.explicit_stageB_workA,
      `KMeansHistory.MetricInput.explicit_stageB_workA_encoded] do
    for ax in (← collectAxioms n) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"

/-! ## Execution checks (compiled code, in the style of `RandomizedExamples.lean`) -/

namespace KMeansGridWork
/-- A three-coordinate objective for the execution check below. -/
def toyObjective : KMeansLinkedGrid.Quadratic (Fin 3) := ⟨0, [(0, 1), (1, 2), (2, -1)], [(0, 1, 1)]⟩
/-- Handed-off counts whose fractional parts `1/2, 1/3, 1/6` form one unit-mass block. -/
def toyCounts : Fin 3 → ℚ := ![1/2, 1/3, 7/6]
end KMeansGridWork

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  -- every definition claimed computable has compiled code and is not marked `noncomputable`
  for n in [``KMeansGridWork.countedRun, ``KMeansGridWork.countedOpenBlock, ``KMeansGridWork.countedCloseBlock,
      ``KMeansGridWork.countedCloseAll, ``KMeansGridWork.countedRounded, ``KMeansGridWork.countedPlan,
      ``KMeansGridWork.countedOutputCounts, ``KMeansPhysicalCopies.rankEquiv,
      ``KMeansPhysicalCopies.PreparedRun.usedLabelsC, ``KMeansPhysicalCopies.PreparedRun.onUsedC,
      ``KMeansPhysicalCopies.PreparedRun.numbered, ``KMeansPhysicalCopies.explicitStars,
      ``KMeansPhysicalCopies.explicitCounts, ``KMeansPhysicalCopies.explicitSlotRun,
      ``KMeansPhysicalCopies.explicitRun, ``KMeansPhysicalCopies.explicitStageBCounted,
      ``KMeansStarPlan.settledTable, ``KMeansGridWork.tabulate, ``KMeansGridWork.readTab,
      ``KMeansGridWork.moveTab, ``KMeansGridWork.finishTab, ``KMeansGridWork.runA,
      ``KMeansGridWork.closeBlockA, ``KMeansGridWork.closeAllTab, ``KMeansGridWork.countedCloseAllA,
      ``KMeansGridWork.closeAllA, ``KMeansGridWork.countedOutputCountsA, ``KMeansGridWork.outputCountsA,
      ``KMeansPhysicalCopies.explicitStageBCountedA, ``KMeansPhysicalCopies.explicitCountsA,
      ``KMeansGridWork.tabulatedRun] do
    if isNoncomputable env n || (IR.findEnvDecl env n).isNone then
      throwError "{n} has no executable code"
  -- one Stage B block rounded by the counted operation: integral output, mass kept, counter within bound
  let r := KMeansGridWork.countedCloseAll KMeansGridWork.toyObjective
    (KMeansBundleClosing.intervalWidth KMeansGridWork.toyCounts) [Finset.univ]
    (KMeansBundleClosing.remainder KMeansGridWork.toyCounts)
  unless (List.finRange 3).map r.1 == [0, 0, 1] do throwError "unexpected rounding output"
  unless r.2 == 152 && r.2 ≤ KMeansGridWork.blockOps KMeansGridWork.toyObjective (Finset.univ : Finset (Fin 3)) do
    throwError "unexpected operation count"

open Lean Elab Command in
run_cmd do
  -- small sizes: the materializing rounding agrees with the project's `closeAll`
  for m in [2, 3, 4] do
    let direct := (List.finRange m).map (KMeansBundleClosing.closeAll (KMeansGridWork.chainObjective m)
      (KMeansBundleClosing.intervalWidth (KMeansGridWork.halfCounts m)) [Finset.univ]
      (KMeansBundleClosing.remainder (KMeansGridWork.halfCounts m)))
    unless (KMeansGridWork.tabulatedRun m).1 == direct do
      throwError "materialized rounding differs from closeAll at m = {m}"
  -- m = 6: the output measured for the project's `closeAll` (87 s in the interpreter)
  unless (KMeansGridWork.tabulatedRun 6).1 == [1, 0, 1, 0, 1, 0] do
    throwError "unexpected output at m = 6"
  -- m = 6, 7, 10, 20: integral outputs, count within the proved bound, total time logged
  let t0 ← IO.monoMsNow
  let mut report := ""
  for m in [6, 7, 10, 20] do
    let r := KMeansGridWork.tabulatedRun m
    unless r.1.all (fun v => v == 0 || v == 1) do throwError "non-integral output at m = {m}"
    let bound := 2 * m + KMeansGridWork.blockOpsA (KMeansGridWork.chainObjective m) (List.finRange m)
    unless r.2 ≤ bound do throwError "count above the bound at m = {m}"
    report := report ++ s!"m={m}: count {r.2} ≤ {bound}; "
  let t1 ← IO.monoMsNow
  -- deterministic checks only; the time is printed for information
  logInfo m!"{report}total {t1 - t0} ms (not checked)"

open Lean Elab Command in
run_cmd do
  -- the compiled code reachable from `explicitRun` (IR call graph: every IR declaration named in a
  -- reachable body) contains the materializing rounding and no function-valued rounding
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo : List Name := [``KMeansPhysicalCopies.explicitRun]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some (.fdecl _ _ _ body _) := IR.findEnvDecl env n then
      for tok in (toString (format body)).split
          (fun c => c == ' ' || c == '(' || c == ')' || c == '\n' || c == ';' || c == ',') do
        let nm := tok.trim.toName
        if !nm.isAnonymous && !seen.contains nm && (IR.findEnvDecl env nm).isSome then
          todo := nm :: todo
  let names := seen.toList.map toString
  for b in ["KMeansBundleClosing.closeAll", "KMeansBundleClosing.roundedCounts", "KMeansStageB.outputCounts",
      "KMeansLinkedGrid.run", "KMeansLinkedGrid.pairMove", "KMeansLinkedGrid.better", "KMeansLinkedGrid.finish"] do
    if names.any (·.startsWith b) then throwError "explicitRun reaches {b}"
  unless names.any (·.startsWith "KMeansGridWork.countedCloseAllA") do
    throwError "explicitRun does not reach the materializing rounding"
  logInfo m!"explicitRun: {seen.size} reachable IR declarations, materializing rounding only"
