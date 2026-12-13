import AssignmentWords
import LPOracleSolve

/-!
# Size of one support query of the restricted squared assignment LP

Toolchain: the project's Lean 4.20.1 (reports 4.20.0, commit b02228b03f65) with Mathlib 5c0c94b3.
This file does not import `OpenAISupportQuery` or `KMeansBoxQuery` (they import all of Mathlib);
it states every input of `openAIQueryBits` directly about the LP data.

`metric_assignment_certificate` obtains its optimal primal/dual certificate from
`small_optimal_pair`, which applies `small_scaled_inequalities` (hence `small_inequalities` and
`small_equalities`) to the joint optimality system `jointRows A (rhs k) (obj d)` with right-hand
side `jointRhs (rhs k) (obj d)`, over nonnegative primal and dual variables plus one nonnegative
slack per joint row. That slack form is the equality system that the support search
`solveWithQueries` (one feasibility query per column, then one exact solve) works on.
Here the slack coefficient is the rational `1`; `small_inequalities` adds its slack after
clearing the scale `Q`, i.e. with rational coefficient `1/Q`. The two systems differ only by
rescaling the slack variables and have the same rows, columns and height bound.
Here it is written out for the facility restriction `F` of an encoded metric `I`:

* rows `rowList I.clients F` (all joint rows, ordered by `constraintRows` and `columns` of
  `AssignmentWords`),
* columns `Fin (colList I.clients F).length` (primal variables, dual variables, slacks),
* matrix `queryMatrix I F` and right-hand side `supportRhs I F`. The squared distances occur
  as coefficients of the duality-gap row and as right-hand sides of the dual rows
  (`supportMatrix_gap`, `supportRhs_dual`).

With `N = I.encode.length`, `Q = I.commonDen ^ 2`, `L = 4N+1` and `K = 2^L`, all computed from
the input, `query_inputs` proves `0 < Q`, `1 ≤ K`, `K ≤ 2^L`, `Scaled Q K` for every
coefficient and every right-hand side, at most `6N²+8N+3 = assignmentRows N` rows and at most
`9N²+12N+4` columns. `query_bits_arith` proves that the right-hand side of `openAIQueryBits`
for these data is at most `31775 (N+1)^5`; `query_shape_arith` bounds the row count
`m = 2·rows + cols` of the boxed question by `21 (N+1)^2` and its box exponent `m(2m+2L+1)` by
`1071 (N+1)^4`. These are bounds on counts, integer heights and exponents (arithmetic on
natural numbers), not on binary machine steps.

`support_sound` checks that the queries ask the right question: if the system is feasible on
a support `S` (`SupportFeasible`, the property each support query decides), then summing the
solution over each column gives an optimal primal/dual pair of the restricted LP.

For a nonempty restriction (an element `f : F`, the hypothesis of
`metric_assignment_certificate`), `support_univ` proves that the starting support of the search,
all columns, is feasible. `search_correct` follows: with any test `q` that decides support
feasibility of these data correctly, `search I F q = some x` for a nonnegative solution `x`.
`columnSums_optimal` gives the optimal pair explicitly as the column sums of `x`.
`recoveredAssignment` turns them into the project's `Assignment` with `from_matrix`.
`searchAssignment` runs the search, checks its output against the system exactly, and returns
that `Assignment`. `searchAssignment_some` shows that it returns `some` in this situation.
-/

namespace KMeansLP.ClaudeAssignmentQuery
open KMeansHistory

/-! ## The equality system of the support search -/

/-- Rows of `jointRows`: primal rows, both halves of dual feasibility, dual nonnegativity,
and the reversed duality-gap row. -/
abbrev JointRow (J F : Type*) := Row J F ⊕ (Col J F ⊕ (Col J F ⊕ (Row J F ⊕ Unit)))

/-- Columns of the slack form: primal variables, dual variables, one slack per joint row. -/
abbrev SlackCol (J F : Type*) := (Col J F ⊕ Row J F) ⊕ JointRow J F

/-! Decidable equality on these index types, assembled from the factors. Synthesizing it
directly on the concrete restriction types exceeds the default `synthInstance.maxSize`.
The instances are local to this file. -/
set_option synthInstance.maxSize 1024 in
local instance rowDecEq {J F : Type*} [DecidableEq J] [DecidableEq F] : DecidableEq (Row J F) :=
  inferInstance
set_option synthInstance.maxSize 1024 in
local instance colDecEq {J F : Type*} [DecidableEq J] [DecidableEq F] : DecidableEq (Col J F) :=
  inferInstance
set_option synthInstance.maxSize 1024 in
local instance jointRowDecEq {J F : Type*} [DecidableEq J] [DecidableEq F] :
    DecidableEq (JointRow J F) := inferInstance
set_option synthInstance.maxSize 1024 in
local instance slackColDecEq {J F : Type*} [DecidableEq J] [DecidableEq F] :
    DecidableEq (SlackCol J F) := inferInstance

/-- The rational distances of the restricted LP, as in `metric_assignment_certificate`. -/
abbrev restrictedDistance (I : MetricInput) (F : Finset (Fin I.n)) (j : I.clients) (i : F) : ℚ :=
  I.d j.val i.val

/-- Coefficients of the slack form of the joint optimality system of the restricted squared
assignment LP `A`, `rhs I.k`, `obj d`. -/
def supportMatrix (I : MetricInput) (F : Finset (Fin I.n)) :
    JointRow I.clients F → SlackCol I.clients F → ℚ
  | r, .inl v => jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) r v
  | r, .inr s => if r = s then 1 else 0

/-- Right-hand side of the same system. -/
def supportRhs (I : MetricInput) (F : Finset (Fin I.n)) (r : JointRow I.clients F) : ℚ :=
  jointRhs (rhs I.k) (obj (restrictedDistance I F)) r

/-- All joint rows, listed in the order of `constraintRows` and `columns`. -/
def rowList {n : ℕ} (C F : Finset (Fin n)) : List (JointRow C F) :=
  (constraintRows C F).map (fun i => (Sum.inl i : JointRow C F)) ++
    ((columns C F).map (fun j => (Sum.inr (Sum.inl j) : JointRow C F)) ++
    ((columns C F).map (fun j => (Sum.inr (Sum.inr (Sum.inl j)) : JointRow C F)) ++
    ((constraintRows C F).map (fun i => (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) : JointRow C F)) ++
    [(Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : JointRow C F)])))

/-- All columns of the slack form: primal variables, dual variables, slacks. -/
def colList {n : ℕ} (C F : Finset (Fin n)) : List (SlackCol C F) :=
  (columns C F).map (fun j => (Sum.inl (Sum.inl j) : SlackCol C F)) ++
    ((constraintRows C F).map (fun i => (Sum.inl (Sum.inr i) : SlackCol C F)) ++
    (rowList C F).map (fun r => (Sum.inr r : SlackCol C F)))

/-- The rational matrix of the support search, with columns indexed by `Fin`. -/
def queryMatrix (I : MetricInput) (F : Finset (Fin I.n)) (r : JointRow I.clients F)
    (j : Fin (colList I.clients F).length) : ℚ :=
  supportMatrix I F r ((colList I.clients F).get j)

/-- The k-means support search on this system, started from the full support, with any
Boolean feasibility test `q` for supports. `solveWithOpenAI` instantiates `q` with OpenAI's
boxed decision on `scaledSupportQuestion (rowList I.clients F) (queryMatrix I F)
(supportRhs I F) Q K T`. -/
def search (I : MetricInput) (F : Finset (Fin I.n))
    (q : Finset (Fin (colList I.clients F).length) → Bool) :
    Option (Fin (colList I.clients F).length → ℚ) :=
  solveWithQueries (rowList I.clients F) (queryMatrix I F) (supportRhs I F) q Finset.univ

/-- Squared distances are coefficients: the duality-gap row. -/
theorem supportMatrix_gap (I : MetricInput) (F : Finset (Fin I.n)) (j : I.clients) (i : F) :
    supportMatrix I F (.inr (.inr (.inr (.inr ())))) (.inl (.inl (.inl (j, i)))) =
      (I.d j.val i.val)^2 := by
  simp only [supportMatrix, jointRows, obj, restrictedDistance, neg_neg]

/-- Squared distances are right-hand sides: the dual rows. -/
theorem supportRhs_dual (I : MetricInput) (F : Finset (Fin I.n)) (j : I.clients) (i : F) :
    supportRhs I F (.inr (.inl (.inl (j, i)))) = -(I.d j.val i.val)^2 := by
  simp only [supportRhs, jointRhs, obj, restrictedDistance]

/-! ## Row and column counts -/

theorem ascending_length {n : ℕ} (S : Finset (Fin n)) : (ascending S).length = S.card := by
  simp [ascending]

theorem columns_length {n : ℕ} (C F : Finset (Fin n)) :
    (columns C F).length = C.card*F.card + F.card := by
  have plen : ((ascending C).product (ascending F)).length = C.card*F.card :=
    (List.length_product (ascending C) (ascending F)).trans (by rw [ascending_length, ascending_length])
  simp only [columns, List.length_append, List.length_map, plen, ascending_length]

theorem constraintRows_length {n : ℕ} (C F : Finset (Fin n)) :
    (constraintRows C F).length = 2*(C.card*F.card) + C.card + 2*F.card + 1 := by
  have plen : ((ascending C).product (ascending F)).length = C.card*F.card :=
    (List.length_product (ascending C) (ascending F)).trans (by rw [ascending_length, ascending_length])
  simp only [constraintRows, List.length_append, List.length_map, List.length_cons,
    List.length_nil, plen, ascending_length]
  ring

/-- Exact row count `6|J||F|+2|J|+6|F|+3`, the cardinality of `JointRow`. -/
theorem rowList_length {n : ℕ} (C F : Finset (Fin n)) :
    (rowList C F).length = 6*(C.card*F.card) + 2*C.card + 6*F.card + 3 := by
  simp only [rowList, List.length_append, List.length_map, List.length_cons, List.length_nil,
    columns_length, constraintRows_length]
  ring

/-- Exact column count `9|J||F|+3|J|+9|F|+4`. -/
theorem colList_length {n : ℕ} (C F : Finset (Fin n)) :
    (colList C F).length = 9*(C.card*F.card) + 3*C.card + 9*F.card + 4 := by
  simp only [colList, List.length_append, List.length_map, columns_length,
    constraintRows_length, rowList_length]
  ring

theorem card_le_length (I : MetricInput) (S : Finset (Fin I.n)) : S.card ≤ I.encode.length :=
  (show S.card ≤ I.n by simpa using Finset.card_le_univ S).trans I.dimension_length

/-- The number of rows is at most `assignmentRows N = 6N²+8N+3`. -/
theorem rowList_le (I : MetricInput) (F : Finset (Fin I.n)) :
    (rowList I.clients F).length ≤ assignmentRows I.encode.length := by
  have hc := card_le_length I I.clients
  have hf := card_le_length I F
  have pp := Nat.mul_le_mul hc hf
  have e : assignmentRows I.encode.length =
      6*(I.encode.length*I.encode.length) + 8*I.encode.length + 3 := by
    unfold assignmentRows; ring
  rw [rowList_length, e]
  omega

/-- The number of columns is at most `9N²+12N+4`. -/
theorem colList_le (I : MetricInput) (F : Finset (Fin I.n)) :
    (colList I.clients F).length ≤ 9*I.encode.length^2 + 12*I.encode.length + 4 := by
  have hc := card_le_length I I.clients
  have hf := card_le_length I F
  have pp := Nat.mul_le_mul hc hf
  have e : 9*I.encode.length^2 + 12*I.encode.length + 4 =
      9*(I.encode.length*I.encode.length) + 12*I.encode.length + 4 := by ring
  rw [colList_length, e]
  omega

theorem rowList_poly (I : MetricInput) (F : Finset (Fin I.n)) :
    (rowList I.clients F).length ≤ 6*(I.encode.length+1)^2 := by
  have h := rowList_le I F
  have e : assignmentRows I.encode.length + (4*I.encode.length+3) = 6*(I.encode.length+1)^2 := by
    unfold assignmentRows; ring
  omega

theorem colList_poly (I : MetricInput) (F : Finset (Fin I.n)) :
    (colList I.clients F).length ≤ 9*(I.encode.length+1)^2 := by
  have h := colList_le I F
  have e : 9*I.encode.length^2 + 12*I.encode.length + 4 + (6*I.encode.length+5) =
      9*(I.encode.length+1)^2 := by ring
  omega

/-! ## Integer heights, including the squared distances -/

theorem supportMatrix_scaled (I : MetricInput) (F : Finset (Fin I.n))
    (r : JointRow I.clients F) (c : SlackCol I.clients F) :
    Scaled (I.commonDen^2) (2^(4*I.encode.length+1)) (supportMatrix I F r c) := by
  obtain ⟨cap, bcap, cb⟩ := assignment_data I F
  have ab : ∀ (i : Row I.clients F) (j : Col I.clients F),
      Scaled (I.commonDen^2) (2^(4*I.encode.length+1)) ((A (J:=I.clients) (I:=F)) i j) :=
    assignment_coeff cap
  have bb : ∀ i : Row I.clients F,
      Scaled (I.commonDen^2) (2^(4*I.encode.length+1)) (rhs I.k i) :=
    assignment_rhs cap bcap
  rcases c with v | s
  · rcases r with i | j | j | r | u <;> rcases v with s | t <;> simp only [supportMatrix, jointRows]
    all_goals first | exact ab .. | exact (ab ..).neg | exact Scaled.zero .. |
      exact (cb _).neg | exact bb _ | split <;> first | exact (Scaled.one cap).neg | exact Scaled.zero ..
  · simp only [supportMatrix]
    split
    · exact Scaled.one cap
    · exact Scaled.zero ..

theorem supportRhs_scaled (I : MetricInput) (F : Finset (Fin I.n)) (r : JointRow I.clients F) :
    Scaled (I.commonDen^2) (2^(4*I.encode.length+1)) (supportRhs I F r) := by
  obtain ⟨cap, bcap, cb⟩ := assignment_data I F
  have bb : ∀ i : Row I.clients F,
      Scaled (I.commonDen^2) (2^(4*I.encode.length+1)) (rhs I.k i) :=
    assignment_rhs cap bcap
  rcases r with i | j | j | r | u <;> simp only [supportRhs, jointRhs]
  all_goals first | exact bb _ | exact cb _ | exact (cb _).neg | exact Scaled.zero ..

/-- All inputs of `openAIQueryBits` for the actual support search, with `Q = commonDen²`,
`L = 4N+1`, `K = 2^L` computed from the metric input, and polynomial row and column counts. -/
theorem query_inputs (I : MetricInput) (F : Finset (Fin I.n)) :
    0 < I.commonDen^2 ∧ 1 ≤ 2^(4*I.encode.length+1) ∧
      2^(4*I.encode.length+1) ≤ 2^(4*I.encode.length+1) ∧
      (∀ i ∈ rowList I.clients F, ∀ j,
        Scaled (I.commonDen^2) (2^(4*I.encode.length+1)) (queryMatrix I F i j)) ∧
      (∀ i ∈ rowList I.clients F,
        Scaled (I.commonDen^2) (2^(4*I.encode.length+1)) (supportRhs I F i)) ∧
      (rowList I.clients F).length ≤ 6*I.encode.length^2 + 8*I.encode.length + 3 ∧
      (colList I.clients F).length ≤ 9*I.encode.length^2 + 12*I.encode.length + 4 :=
  ⟨pow_pos I.den_positive 2, Nat.one_le_two_pow, le_rfl,
    fun i _ _ => supportMatrix_scaled I F i _, fun i _ => supportRhs_scaled I F i,
    rowList_le I F, colList_le I F⟩

/-! ## The `openAIQueryBits` bound as a polynomial in `N` -/

/-- The right-hand side of `openAIQueryBits` for `r` rows, `n` columns and heights `2^L`,
with its `let`s expanded. -/
def queryBitsBound (r n L : ℕ) : ℕ :=
  2*n+1 + (2*(2*r+n)+1 + (2*((2*r+n)*(2*(2*r+n)+2*L+1)+1)+1 +
    (2*r+n)*(2*(2*(n*(2*(3*L+6)+2))+1+(3*L+6))+2)))

theorem queryBitsBound_mono {r r' n n' L L' : ℕ} (hr : r ≤ r') (hn : n ≤ n') (hL : L ≤ L') :
    queryBitsBound r n L ≤ queryBitsBound r' n' L' := by
  have hm : 2*r+n ≤ 2*r'+n' := by omega
  have hD : (2*r+n)*(2*(2*r+n)+2*L+1) ≤ (2*r'+n')*(2*(2*r'+n')+2*L'+1) :=
    Nat.mul_le_mul hm (by omega)
  have hw : n*(2*(3*L+6)+2) ≤ n'*(2*(3*L'+6)+2) := Nat.mul_le_mul hn (by omega)
  have hrow : (2*r+n)*(2*(2*(n*(2*(3*L+6)+2))+1+(3*L+6))+2) ≤
      (2*r'+n')*(2*(2*(n'*(2*(3*L'+6)+2))+1+(3*L'+6))+2) :=
    Nat.mul_le_mul hm (by omega)
  unfold queryBitsBound
  omega

theorem queryBitsBound_poly (M : ℕ) (hM : 0 < M) :
    queryBitsBound (6*M^2) (9*M^2) (4*M) ≤ 31775*M^5 := by
  have e : queryBitsBound (6*M^2) (9*M^2) (4*M) =
      18144*M^5 + 12348*M^4 + 840*M^3 + 438*M^2 + 5 := by
    unfold queryBitsBound; ring
  have h4 : M^4 ≤ M^5 := Nat.pow_le_pow_right hM (by norm_num)
  have h3 : M^3 ≤ M^5 := Nat.pow_le_pow_right hM (by norm_num)
  have h2 : M^2 ≤ M^5 := Nat.pow_le_pow_right hM (by norm_num)
  have h0 : 1 ≤ M^5 := Nat.one_le_pow _ _ hM
  rw [e]
  omega

/-- Arithmetic only: the right-hand side of `openAIQueryBits`, instantiated with the row list,
column count and height exponent `L = 4N+1` of the actual support search, is at most
`31775 (N+1)^5` for `N = I.encode.length`. The `let`s are those of `openAIQueryBits`. -/
theorem query_bits_arith (I : MetricInput) (F : Finset (Fin I.n)) :
    let n := (colList I.clients F).length
    let L := 4*I.encode.length+1
    let m := 2*(rowList I.clients F).length+n
    let D := m*(2*m+2*L+1)
    let field := 3*L+6
    let row := 2*(n*(2*field+2))+1+field
    2*n+1 + (2*m+1 + (2*(D+1)+1 + m*(2*row+2))) ≤ 31775*(I.encode.length+1)^5 := by
  show queryBitsBound (rowList I.clients F).length (colList I.clients F).length
    (4*I.encode.length+1) ≤ 31775*(I.encode.length+1)^5
  exact (queryBitsBound_mono (rowList_poly I F) (colList_poly I F) (by omega)).trans
    (queryBitsBound_poly (I.encode.length+1) (Nat.succ_pos _))

theorem box_exponent_poly {r n N : ℕ} (hr : r ≤ 6*(N+1)^2) (hn : n ≤ 9*(N+1)^2) :
    (2*r+n)*(2*(2*r+n)+2*(4*N+1)+1) ≤ 1071*(N+1)^4 := by
  have hm : 2*r+n ≤ 21*(N+1)^2 := by omega
  have e : 9*(N+1)^2 = 9*(N*N) + 18*N + 9 := by ring
  have hl : 2*(2*r+n)+2*(4*N+1)+1 ≤ 51*(N+1)^2 := by omega
  calc (2*r+n)*(2*(2*r+n)+2*(4*N+1)+1) ≤ (21*(N+1)^2)*(51*(N+1)^2) := Nat.mul_le_mul hm hl
    _ = 1071*(N+1)^4 := by ring

/-- Arithmetic only: the boxed question `scaledSupportQuestion` built from these data has
`m = 2·rows + cols ≤ 21 (N+1)²` rows (`supportBoxQuestion_rows`), and the exponent
`m(2m+2L+1)` of its box bound (`supportBoxQuestion_bound`, `L = 4N+1`) is at most
`1071 (N+1)^4`. -/
theorem query_shape_arith (I : MetricInput) (F : Finset (Fin I.n)) :
    2*(rowList I.clients F).length + (colList I.clients F).length ≤ 21*(I.encode.length+1)^2 ∧
      (2*(rowList I.clients F).length + (colList I.clients F).length)*
        (2*(2*(rowList I.clients F).length + (colList I.clients F).length) +
          2*(4*I.encode.length+1) + 1) ≤ 1071*(I.encode.length+1)^4 := by
  have hr := rowList_poly I F
  have hn := colList_poly I F
  exact ⟨by omega, box_exponent_poly hr hn⟩

/-! ## The queries ask the right question

A yes-instance of the support query for any support `S` yields an optimal primal/dual pair of
the restricted squared assignment LP: add up the solution entries over each column of
`colList`. -/

section Semantics
open KMeansPivot Matrix

theorem ascending_mem {n : ℕ} {S : Finset (Fin n)} (j : S) : j ∈ ascending S := by
  simp [ascending]

theorem columns_complete {n : ℕ} (C F : Finset (Fin n)) (j : Col C F) : j ∈ columns C F := by
  rcases j with ⟨j, f⟩ | f <;> simp [columns, ascending_mem]

theorem constraintRows_complete {n : ℕ} (C F : Finset (Fin n)) (r : Row C F) :
    r ∈ constraintRows C F := by
  rcases r with j | ⟨j, f⟩ | ⟨⟩ | f | ⟨j, f⟩ | f
  all_goals simp [constraintRows, service, link, budget, upper, xLower, yLower, ascending_mem]

/-- Every joint row is a row of the support query. -/
theorem rowList_complete {n : ℕ} (C F : Finset (Fin n)) (r : JointRow C F) : r ∈ rowList C F := by
  rcases r with i | j | j | i | ⟨⟩
  all_goals simp [rowList, columns_complete, constraintRows_complete]

theorem moment_fiber {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (g : Fin n → α)
    (f : α → ℚ) (S : Finset (Fin n)) (w : Fin n → ℚ) :
    moment S (fun j => f (g j)) w = ∑ c, f c * ∑ j ∈ S with g j = c, w j := by
  have h := Finset.sum_fiberwise S g (fun j => f (g j) * w j)
  calc moment S (fun j => f (g j)) w = ∑ j ∈ S, f (g j) * w j := rfl
    _ = ∑ c, ∑ j ∈ S with g j = c, f (g j) * w j := h.symm
    _ = ∑ c, f c * ∑ j ∈ S with g j = c, w j := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

/-- A yes-instance of the support query for `S` gives an optimal primal/dual pair of the
restricted squared assignment LP, obtained by adding up the solution over each column. -/
theorem support_sound (I : MetricInput) (F : Finset (Fin I.n))
    (S : Finset (Fin (colList I.clients F).length))
    (feas : SupportFeasible (rowList I.clients F) (queryMatrix I F) (supportRhs I F) S) :
    ∃ (z : Col I.clients F → ℚ) (y : Row I.clients F → ℚ), 0 ≤ z ∧
      A (J:=I.clients) (I:=F) *ᵥ z ≤ rhs I.k ∧ 0 ≤ y ∧
      (A (J:=I.clients) (I:=F)).transpose *ᵥ y = obj (restrictedDistance I F) ∧
      obj (restrictedDistance I F) ⬝ᵥ z = rhs I.k ⬝ᵥ y := by
  obtain ⟨w, wn, eq⟩ := feas
  let g : Fin (colList I.clients F).length → SlackCol I.clients F :=
    fun j => (colList I.clients F).get j
  let W : SlackCol I.clients F → ℚ := fun c => ∑ j ∈ S with g j = c, w j
  have Wn : ∀ c, 0 ≤ W c := fun c =>
    Finset.sum_nonneg fun j hj => wn j (Finset.mem_filter.mp hj).1
  have row (r : JointRow I.clients F) :
      (jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
        (fun v => W (.inl v))) r + W (.inr r) =
        jointRhs (rhs I.k) (obj (restrictedDistance I F)) r := by
    have h1 : moment S (queryMatrix I F r) w = ∑ c, supportMatrix I F r c * W c :=
      moment_fiber g (supportMatrix I F r) S w
    have h2 : ∑ c, supportMatrix I F r c * W c =
        (jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
          (fun v => W (.inl v))) r + W (.inr r) := by
      rw [Fintype.sum_sum_type]
      simp only [supportMatrix, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, mulVec, dotProduct]
    exact h2.symm.trans (h1.symm.trans (eq r (rowList_complete _ _ r)))
  have le : jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
      (fun v => W (.inl v)) ≤ jointRhs (rhs I.k) (obj (restrictedDistance I F)) := by
    intro r
    have h1 := row r
    have h2 := Wn (.inr r)
    linarith
  obtain ⟨p, n, d, gap⟩ := joint_feasible _ _ _ _ le
  refine ⟨_, _, ?_, p, n, d, (weak_duality _ _ _ _ _ p n d).antisymm gap⟩
  exact fun _ => Wn _

/-! ## The full support is feasible, and the search returns an assignment -/

/-- Every column of the slack form is a column of the support query. -/
theorem colList_complete {n : ℕ} (C F : Finset (Fin n)) (c : SlackCol C F) :
    c ∈ colList C F := by
  rcases c with (j | i) | r
  all_goals simp [colList, columns_complete, constraintRows_complete, rowList_complete]

/-- An optimal primal/dual pair satisfies the joint system (the private `joint_pack` of
`ScaledLPCertificate`, restated). -/
theorem optimal_joint {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]
    (a : Matrix R C ℚ) (b : R → ℚ) (c : C → ℚ)
    (z : C → ℚ) (w : R → ℚ) (p : a *ᵥ z ≤ b) (n : 0 ≤ w)
    (e : a.transpose *ᵥ w = c) (val : c ⬝ᵥ z = b ⬝ᵥ w) :
    jointRows a b c *ᵥ Sum.elim z w ≤ jointRhs b c := by
  rintro (i|j|j|i|u)
  · simpa only [mulVec,dotProduct,Fintype.sum_sum_type,jointRows,jointRhs,Sum.elim_inl,
      Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero] using p i
  · simpa only [mulVec,dotProduct,Fintype.sum_sum_type,jointRows,jointRhs,Sum.elim_inl,
      Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,transpose_apply] using (congrFun e j).le
  · simpa only [mulVec,dotProduct,Fintype.sum_sum_type,jointRows,jointRhs,Sum.elim_inl,
      Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,transpose_apply,neg_mul,
      Finset.sum_neg_distrib,neg_le_neg_iff] using (congrFun e j).symm.le
  · simpa only [mulVec,dotProduct,Fintype.sum_sum_type,jointRows,jointRhs,Sum.elim_inl,
      Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,ite_mul,neg_mul,one_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,Left.neg_nonpos_iff,Pi.zero_apply] using n i
  · simp only [mulVec,dotProduct,Fintype.sum_sum_type,jointRows,jointRhs,Sum.elim_inl,
      Sum.elim_inr,neg_mul,Finset.sum_neg_distrib] at val ⊢
    linarith

/-- Spreading `X c` evenly over the indices `j` with `g j = c` and adding back gives `X c`. -/
theorem fiber_average {α : Type*} [DecidableEq α] {n : ℕ} (g : Fin n → α) (X : α → ℚ)
    (c : α) (hc : ∃ j, g j = c) :
    ∑ j ∈ Finset.univ with g j = c,
      X (g j) / ((Finset.univ.filter fun i => g i = g j).card : ℚ) = X c := by
  obtain ⟨j0, hj0⟩ := hc
  have pos : (0 : ℚ) < ((Finset.univ.filter fun i => g i = c).card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩)
  have e : ∀ j ∈ Finset.univ.filter (fun i => g i = c),
      X (g j) / ((Finset.univ.filter fun i => g i = g j).card : ℚ) =
        X c / ((Finset.univ.filter fun i => g i = c).card : ℚ) := fun j hj => by
    rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, mul_div_assoc',
    mul_div_cancel_left₀ _ pos.ne']

/-- For a nonempty restriction, the starting support of the search (all columns) is feasible.
The witness spreads the slack form of the optimal pair of `metric_assignment_certificate`
evenly over the indices of each column of `colList`. -/
theorem support_univ (I : MetricInput) (F : Finset (Fin I.n)) (f : F) :
    SupportFeasible (rowList I.clients F) (queryMatrix I F) (supportRhs I F) Finset.univ := by
  obtain ⟨-, -, -, z, y, zn, p, yn, du, val, -, -⟩ := metric_assignment_certificate I F f
  have le : jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
      Sum.elim z y ≤ jointRhs (rhs I.k) (obj (restrictedDistance I F)) :=
    optimal_joint _ _ _ z y p yn du val
  let X : SlackCol I.clients F → ℚ := Sum.elim (Sum.elim z y) fun r =>
    jointRhs (rhs I.k) (obj (restrictedDistance I F)) r -
      (jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
        Sum.elim z y) r
  have Xn : ∀ c, 0 ≤ X c := by
    rintro ((j | i) | r)
    · exact zn j
    · exact yn i
    · exact sub_nonneg.mpr (le r)
  let g : Fin (colList I.clients F).length → SlackCol I.clients F :=
    fun j => (colList I.clients F).get j
  have hg : ∀ c, ∃ j, g j = c := fun c => List.mem_iff_get.mp (colList_complete _ _ c)
  refine ⟨fun j => X (g j) / ((Finset.univ.filter fun i => g i = g j).card : ℚ),
    fun j _ => div_nonneg (Xn _) (Nat.cast_nonneg _), fun r _ => ?_⟩
  have h1 := moment_fiber g (supportMatrix I F r) Finset.univ
    (fun j => X (g j) / ((Finset.univ.filter fun i => g i = g j).card : ℚ))
  have h2 : ∑ c, supportMatrix I F r c * X c =
      (jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
        (fun v => X (.inl v))) r + X (.inr r) := by
    rw [Fintype.sum_sum_type]
    simp only [supportMatrix, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, mulVec, dotProduct]
  have h3 : (jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
      (fun v => X (.inl v))) r + X (.inr r) = supportRhs I F r := by
    show (jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
        Sum.elim z y) r + (jointRhs (rhs I.k) (obj (restrictedDistance I F)) r -
        (jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
          Sum.elim z y) r) = jointRhs (rhs I.k) (obj (restrictedDistance I F)) r
    ring
  calc moment Finset.univ (queryMatrix I F r)
        (fun j => X (g j) / ((Finset.univ.filter fun i => g i = g j).card : ℚ))
      = ∑ c, supportMatrix I F r c * ∑ j ∈ Finset.univ with g j = c,
          X (g j) / ((Finset.univ.filter fun i => g i = g j).card : ℚ) := h1
    _ = ∑ c, supportMatrix I F r c * X c :=
        Finset.sum_congr rfl fun c _ => by rw [fiber_average g X c (hg c)]
    _ = supportRhs I F r := h2.trans h3

/-- With any test `q` that decides feasibility of supports of these data correctly, the
search from the full support returns a nonnegative solution of the system, and the
restricted LP has an optimal primal/dual pair (`support_sound`). -/
theorem search_correct (I : MetricInput) (F : Finset (Fin I.n)) (f : F)
    (q : Finset (Fin (colList I.clients F).length) → Bool)
    (reflect : ∀ T, q T = true ↔
      SupportFeasible (rowList I.clients F) (queryMatrix I F) (supportRhs I F) T) :
    ∃ x, search I F q = some x ∧ (∀ j, 0 ≤ x j) ∧
      (∀ r ∈ rowList I.clients F,
        moment Finset.univ (queryMatrix I F r) x = supportRhs I F r) ∧
      ∃ (z : Col I.clients F → ℚ) (y : Row I.clients F → ℚ), 0 ≤ z ∧
        A (J:=I.clients) (I:=F) *ᵥ z ≤ rhs I.k ∧ 0 ≤ y ∧
        (A (J:=I.clients) (I:=F)).transpose *ᵥ y = obj (restrictedDistance I F) ∧
        obj (restrictedDistance I F) ⬝ᵥ z = rhs I.k ⬝ᵥ y := by
  obtain ⟨x, hx, xn, -, eqs⟩ := solveWithQueries_correct _ _ _ q reflect _ (support_univ I F f)
  exact ⟨x, hx, xn, eqs, support_sound I F _ ⟨x, fun j _ => xn j, eqs⟩⟩

/-- Column sums of a vector indexed by the columns of the support query. -/
def columnSums (I : MetricInput) (F : Finset (Fin I.n))
    (x : Fin (colList I.clients F).length → ℚ) (c : SlackCol I.clients F) : ℚ :=
  ∑ j ∈ Finset.univ with (colList I.clients F).get j = c, x j

/-- Primal part of the column sums. -/
def primalOf (I : MetricInput) (F : Finset (Fin I.n))
    (x : Fin (colList I.clients F).length → ℚ) : Col I.clients F → ℚ :=
  fun j => columnSums I F x (.inl (.inl j))

/-- Dual part of the column sums. -/
def dualOf (I : MetricInput) (F : Finset (Fin I.n))
    (x : Fin (colList I.clients F).length → ℚ) : Row I.clients F → ℚ :=
  fun i => columnSums I F x (.inl (.inr i))

/-- A nonnegative solution of the system on the full support gives, through its column sums,
an optimal primal/dual pair of the restricted LP (explicit form of `support_sound`). -/
theorem columnSums_optimal (I : MetricInput) (F : Finset (Fin I.n))
    (x : Fin (colList I.clients F).length → ℚ) (xn : ∀ j, 0 ≤ x j)
    (eqs : ∀ r ∈ rowList I.clients F,
      moment Finset.univ (queryMatrix I F r) x = supportRhs I F r) :
    0 ≤ primalOf I F x ∧ A (J:=I.clients) (I:=F) *ᵥ primalOf I F x ≤ rhs I.k ∧
      0 ≤ dualOf I F x ∧
      (A (J:=I.clients) (I:=F)).transpose *ᵥ dualOf I F x = obj (restrictedDistance I F) ∧
      obj (restrictedDistance I F) ⬝ᵥ primalOf I F x = rhs I.k ⬝ᵥ dualOf I F x := by
  let g : Fin (colList I.clients F).length → SlackCol I.clients F :=
    fun j => (colList I.clients F).get j
  let W : SlackCol I.clients F → ℚ := columnSums I F x
  have Wn : ∀ c, 0 ≤ W c := fun _ => Finset.sum_nonneg fun j _ => xn j
  have row (r : JointRow I.clients F) :
      (jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
        (fun v => W (.inl v))) r + W (.inr r) =
        jointRhs (rhs I.k) (obj (restrictedDistance I F)) r := by
    have h1 : moment Finset.univ (queryMatrix I F r) x = ∑ c, supportMatrix I F r c * W c :=
      moment_fiber g (supportMatrix I F r) Finset.univ x
    have h2 : ∑ c, supportMatrix I F r c * W c =
        (jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
          (fun v => W (.inl v))) r + W (.inr r) := by
      rw [Fintype.sum_sum_type]
      simp only [supportMatrix, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, mulVec, dotProduct]
    exact h2.symm.trans (h1.symm.trans (eqs r (rowList_complete _ _ r)))
  have le : jointRows (A (J:=I.clients) (I:=F)) (rhs I.k) (obj (restrictedDistance I F)) *ᵥ
      (fun v => W (.inl v)) ≤ jointRhs (rhs I.k) (obj (restrictedDistance I F)) := by
    intro r
    have h1 := row r
    have h2 := Wn (.inr r)
    linarith
  obtain ⟨p, n, d, gap⟩ := joint_feasible _ _ _ _ le
  exact ⟨fun _ => Wn _, p, n, d, (weak_duality _ _ _ _ _ p n d).antisymm gap⟩

/-- The project's `Assignment` (as produced by `from_matrix`) from a nonnegative solution of
the system on the full support. -/
def recoveredAssignment (I : MetricInput) (F : Finset (Fin I.n))
    (x : Fin (colList I.clients F).length → ℚ) (xn : ∀ j, 0 ≤ x j)
    (eqs : ∀ r ∈ rowList I.clients F,
      moment Finset.univ (queryMatrix I F r) x = supportRhs I F r) :
    Assignment (restrictedDistance I F) I.k :=
  from_matrix _ _ (primalOf I F x) (dualOf I F x) (columnSums_optimal I F x xn eqs).2.1
    (columnSums_optimal I F x xn eqs).2.2.1 (columnSums_optimal I F x xn eqs).2.2.2.1
    (columnSums_optimal I F x xn eqs).2.2.2.2

/-- Run the support search with the test `q`, check its output against the system exactly,
and return the recovered `Assignment`. -/
def searchAssignment (I : MetricInput) (F : Finset (Fin I.n))
    (q : Finset (Fin (colList I.clients F).length) → Bool) :
    Option (Assignment (restrictedDistance I F) I.k) :=
  match search I F q with
  | none => none
  | some x =>
    if h : (∀ j, 0 ≤ x j) ∧ ∀ r ∈ rowList I.clients F,
        moment Finset.univ (queryMatrix I F r) x = supportRhs I F r then
      some (recoveredAssignment I F x h.1 h.2)
    else none

/-- For a nonempty restriction and any correct feasibility test, `searchAssignment` returns an
assignment, namely the one recovered from the search output. -/
theorem searchAssignment_some (I : MetricInput) (F : Finset (Fin I.n)) (f : F)
    (q : Finset (Fin (colList I.clients F).length) → Bool)
    (reflect : ∀ T, q T = true ↔
      SupportFeasible (rowList I.clients F) (queryMatrix I F) (supportRhs I F) T) :
    ∃ x xn eqs, search I F q = some x ∧
      searchAssignment I F q = some (recoveredAssignment I F x xn eqs) := by
  obtain ⟨x, hx, xn, eqs, -⟩ := search_correct I F f q reflect
  refine ⟨x, xn, eqs, hx, ?_⟩
  unfold searchAssignment
  rw [hx]
  exact dif_pos ⟨xn, eqs⟩

end Semantics

#print axioms supportMatrix_gap
#print axioms supportRhs_dual
#print axioms query_inputs
#print axioms query_bits_arith
#print axioms query_shape_arith
#print axioms support_sound
#print axioms support_univ
#print axioms search_correct
#print axioms columnSums_optimal
#print axioms searchAssignment_some
end KMeansLP.ClaudeAssignmentQuery

open Lean Elab Command in
run_cmd do
  for n in [`KMeansLP.ClaudeAssignmentQuery.supportMatrix_gap,
      `KMeansLP.ClaudeAssignmentQuery.supportRhs_dual,
      `KMeansLP.ClaudeAssignmentQuery.rowList_length,
      `KMeansLP.ClaudeAssignmentQuery.colList_length,
      `KMeansLP.ClaudeAssignmentQuery.supportMatrix_scaled,
      `KMeansLP.ClaudeAssignmentQuery.supportRhs_scaled,
      `KMeansLP.ClaudeAssignmentQuery.query_inputs,
      `KMeansLP.ClaudeAssignmentQuery.query_bits_arith,
      `KMeansLP.ClaudeAssignmentQuery.query_shape_arith,
      `KMeansLP.ClaudeAssignmentQuery.support_sound,
      `KMeansLP.ClaudeAssignmentQuery.support_univ,
      `KMeansLP.ClaudeAssignmentQuery.search_correct,
      `KMeansLP.ClaudeAssignmentQuery.columnSums_optimal,
      `KMeansLP.ClaudeAssignmentQuery.recoveredAssignment,
      `KMeansLP.ClaudeAssignmentQuery.searchAssignment,
      `KMeansLP.ClaudeAssignmentQuery.searchAssignment_some] do
    for ax in (← collectAxioms n) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
