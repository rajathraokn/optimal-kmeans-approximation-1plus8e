import ClaudeFieldIndex
import ClaudeFieldContext
import ClaudeFieldEntryMachine

/-!
# The four field machines and the closed query machine

OpenAI's pinned Lean 4.34.1 only.

* `colsM`, `rowsM`, `boundM` and `rowWordsM` are the four field machines on the input word. The
  column and row counts are the unary lengths of the encoded index lists. The box bound is
  `certificateBound m (2^(4N+1))` in binary, from OpenAI's factorial, power and product machines,
  with `m` the row count and `N` the length of the metric word. The row field tabulates the
  entry words over the index lists.
* `colsM_restricted`, `rowsM_restricted`, `boundM_restricted` and `rowWordsM_restricted`: on
  every square table and restriction they agree with `colsField`, `rowsField`, `boundField` and
  `rowWordsField` of `ClaudeQueryWord`.
* `queryMachine` assembles the four with OpenAI's pair constructor and composes the result with
  OpenAI's exact solver. `queryMachine_solves`: on every square table, restriction and feasible
  query it outputs the encoded vector that satisfies every query row within the box, in time
  polynomial in the input length, with polynomial output length. `queryMachine_solves_metric`
  evaluates both bounds at `3N+1`. The only premises are squareness and feasibility.
-/

namespace KMeansLP.FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansLP.QueryInput KMeansBoxQuery
open scoped BigOperators

/-- The encoded slack-form columns of the input. -/
noncomputable def colIdxOf (w : List Bool) : List Bool := colIdxW (clientMaskOf w) (facMaskOf w)
/-- The encoded joint rows of the input. -/
noncomputable def rowIdxOf (w : List Bool) : List Bool := rowIdxW (clientMaskOf w) (facMaskOf w)

/-- Column count in unary. -/
noncomputable def colsM (w : List Bool) : List Bool := lenUnary (colIdxOf w)

/-- Row count in unary: twice the joint rows, then one nonnegativity row per column. -/
noncomputable def rowsM (w : List Bool) : List Bool :=
  lenUnary (rowIdxOf w) ++ lenUnary (rowIdxOf w) ++ colsM w

/-- The coefficient cap `2^(4N+1)` in binary, `N` the length of the metric word. -/
noncomputable def capW (w : List Bool) : List Bool :=
  NaturalArray.exponentiate (pairBits (RepeatedAppend.copies 4 (metricOf w) ++ [true], (2:ℕ).bits))

/-- `m·K²+1` in binary, `m` the row count and `K` the cap. -/
noncomputable def baseW (w : List Bool) : List Bool :=
  (value (UnaryResources.lengthBits (rowsM w)) * (value (capW w) * value (capW w)) + 1).bits

/-- The box bound `m!·(m·K²+1)^m` in binary. -/
noncomputable def boundM (w : List Bool) : List Bool :=
  (value (NaturalArray.factorialWords (rowsM w)) *
    value (NaturalArray.exponentiate (pairBits (rowsM w, baseW w)))).bits

/-- The encoded rows. -/
noncomputable def rowWordsM (w : List Bool) : List Bool :=
  rowWordsOf (ctxOf w) (colIdxOf w) (rowIdxOf w)

noncomputable def colsM_computes : PolyComputes colsM := by
  exact lenUnary_computes (colIdxW_computes clientMaskOf_computes facMaskOf_computes)

noncomputable def rowsM_computes : PolyComputes rowsM := by
  have hr := lenUnary_computes (rowIdxW_computes clientMaskOf_computes facMaskOf_computes)
  exact (hr.append hr).append colsM_computes

/-- The cap machine: `2` raised to the length of four copies of the metric word plus one. -/
private noncomputable def capW_computes : PolyComputes capW := by
  have h := ((((UnaryResources.copy_computes (const_computes (List.replicate 4 true))
    metricOf_computes).append (const_computes [true])).pair
    (const_computes (2:ℕ).bits)).comp NaturalArray.exponentiate_computes)
  simp only [List.length_replicate, Function.comp_def] at h
  exact h

/-- The base machine: `m·K²+1` from the unary row count and the cap. -/
private noncomputable def baseW_computes : PolyComputes baseW := by
  have h := NatOps.add (NatOps.mul (rowsM_computes.comp UnaryResources.lengthBits_computes)
    (NatOps.mul capW_computes capW_computes)) (const_computes (1:ℕ).bits)
  simp only [Function.comp_def, value_bits] at h
  exact h

noncomputable def boundM_computes : PolyComputes boundM := by
  have h := NatOps.mul (rowsM_computes.comp NaturalArray.factorialWords_computes)
    ((rowsM_computes.pair baseW_computes).comp NaturalArray.exponentiate_computes)
  simp only [Function.comp_def] at h
  exact h

noncomputable def rowWordsM_computes : PolyComputes rowWordsM := by
  exact rowWordsOf_computes ctxOf_computes
    (colIdxW_computes clientMaskOf_computes facMaskOf_computes)
    (rowIdxW_computes clientMaskOf_computes facMaskOf_computes)

private theorem colIdxOf_restricted (T : Table) (F : Finset (Fin T.n)) :
    colIdxOf (restrictedInput T F) = WordList.encode ((colList T.clients F).map scW) := by
  rw [colIdxOf, clientMaskOf_restricted, facMaskOf_restricted, colIdxW_mask]

private theorem rowIdxOf_restricted (T : Table) (F : Finset (Fin T.n)) :
    rowIdxOf (restrictedInput T F) = WordList.encode ((rowList T.clients F).map jrW) := by
  rw [rowIdxOf, clientMaskOf_restricted, facMaskOf_restricted, rowIdxW_mask]

private theorem colsM_rep (T : Table) (F : Finset (Fin T.n)) :
    colsM (restrictedInput T F) =
      List.replicate (9*(T.clients.card*F.card) + 3*T.clients.card + 9*F.card + 4) true := by
  rw [colsM, colIdxOf_restricted, lenUnary_encode, List.length_map, colList_length]

private theorem rowsM_rep (T : Table) (F : Finset (Fin T.n)) :
    rowsM (restrictedInput T F) =
      List.replicate (21*(T.clients.card*F.card) + 7*T.clients.card + 21*F.card + 10) true := by
  rw [rowsM, colsM_rep, rowIdxOf_restricted, lenUnary_encode, List.length_map, rowList_length,
    List.replicate_append_replicate, List.replicate_append_replicate]
  congr 1
  ring

private theorem capW_restricted (T : Table) (F : Finset (Fin T.n)) :
    capW (restrictedInput T F) = (2^(4*T.encode.length+1)).bits := by
  rw [capW, NaturalArray.exponentiate_pair, List.length_append, RepeatedAppend.length_copies,
    metricOf_restricted, List.length_singleton]

theorem colsM_restricted (T : Table) (sq : T.Square) (F : Finset (Fin T.n)) :
    colsM (restrictedInput T F) = colsField (restrictedInput T F) := by
  rw [(fields_restrictedInput T sq F).1, colsM_rep]

theorem rowsM_restricted (T : Table) (sq : T.Square) (F : Finset (Fin T.n)) :
    rowsM (restrictedInput T F) = rowsField (restrictedInput T F) := by
  rw [(fields_restrictedInput T sq F).2.1, rowsM_rep]

theorem boundM_restricted (T : Table) (sq : T.Square) (F : Finset (Fin T.n)) :
    boundM (restrictedInput T F) = boundField (restrictedInput T F) := by
  rw [(fields_restrictedInput T sq F).2.2.1]
  simp only [boundM, baseW, capW_restricted, rowsM_rep, UnaryResources.lengthBits_eq,
    List.length_replicate, value_bits, NaturalArray.factorialWords_replicate,
    NaturalArray.exponentiate_pair, certificateBound, pow_two]

theorem rowWordsM_restricted (T : Table) (sq : T.Square) (F : Finset (Fin T.n)) :
    rowWordsM (restrictedInput T F) = rowWordsField (restrictedInput T F) := by
  rw [(fields_restrictedInput T sq F).2.2.2, rowWordsM, colIdxOf_restricted,
    rowIdxOf_restricted]
  exact rowWordsOf_spec (ctxOf_restricted T sq F)

/-- The four field machines, assembled into the query word and composed with OpenAI's exact
solver. -/
noncomputable def queryMachine :=
  (assembleBoxWord_computes colsM_computes rowsM_computes boundM_computes
    rowWordsM_computes).comp BinaryExactSolve.run_computes

/-- On every square table, restriction and feasible query, the query machine outputs the encoded
vector that satisfies every query row within the box, in polynomial time and with polynomial
output length. -/
theorem queryMachine_solves (T : Table) (sq : T.Square) (F : Finset (Fin T.n))
    (feasible : (T.question F T.encode.length).HasWitness) :
    let q := T.question F T.encode.length
    let w := restrictedInput T F
    ∃ x : Fin q.cols → ℚ,
      Nonempty (Turing.TM2OutputsInTime queryMachine.program.machine w
        (some (true :: RationalMatrix.rowEncode x)) (queryMachine.time.eval w.length)) ∧
      (true :: RationalMatrix.rowEncode x).length ≤ queryMachine.lengthPolynomial.eval w.length ∧
      (∀ i, (∑ j, (q.coeff i j : ℚ) * x j) ≤ (q.rhs i : ℚ)) ∧ ∀ j, |x j| ≤ (q.bound : ℚ) := by
  exact restricted_query_machine_of_fields colsM_computes rowsM_computes boundM_computes
    rowWordsM_computes T sq F (colsM_restricted T sq F) (rowsM_restricted T sq F)
    (boundM_restricted T sq F) (rowWordsM_restricted T sq F) feasible

/-- `queryMachine_solves` with both bounds evaluated at `3N+1`, `N` the length of the metric
word. -/
theorem queryMachine_solves_metric (T : Table) (sq : T.Square) (F : Finset (Fin T.n))
    (feasible : (T.question F T.encode.length).HasWitness) :
    let q := T.question F T.encode.length
    ∃ x : Fin q.cols → ℚ,
      Nonempty (Turing.TM2OutputsInTime queryMachine.program.machine (restrictedInput T F)
        (some (true :: RationalMatrix.rowEncode x)) (queryMachine.time.eval (3*T.encode.length+1))) ∧
      (true :: RationalMatrix.rowEncode x).length ≤
        queryMachine.lengthPolynomial.eval (3*T.encode.length+1) ∧
      (∀ i, (∑ j, (q.coeff i j : ℚ) * x j) ≤ (q.rhs i : ℚ)) ∧ ∀ j, |x j| ≤ (q.bound : ℚ) := by
  exact restricted_query_machine_of_fields_metric colsM_computes rowsM_computes boundM_computes
    rowWordsM_computes T sq F (colsM_restricted T sq F) (rowsM_restricted T sq F)
    (boundM_restricted T sq F) (rowWordsM_restricted T sq F) feasible

#print axioms queryMachine
#print axioms queryMachine_solves
#print axioms queryMachine_solves_metric
#print axioms colsM_restricted
#print axioms rowsM_restricted
#print axioms boundM_restricted
#print axioms rowWordsM_restricted
end KMeansLP.FieldMachines

open Lean Elab Command in
run_cmd do
  for decl in [`KMeansLP.FieldMachines.queryMachine,
      `KMeansLP.FieldMachines.queryMachine_solves,
      `KMeansLP.FieldMachines.queryMachine_solves_metric,
      `KMeansLP.FieldMachines.colsM_computes,
      `KMeansLP.FieldMachines.rowsM_computes,
      `KMeansLP.FieldMachines.boundM_computes,
      `KMeansLP.FieldMachines.rowWordsM_computes,
      `KMeansLP.FieldMachines.colsM_restricted,
      `KMeansLP.FieldMachines.rowsM_restricted,
      `KMeansLP.FieldMachines.boundM_restricted,
      `KMeansLP.FieldMachines.rowWordsM_restricted,
      `KMeansLP.FieldMachines.rowWordsOf_spec,
      `KMeansLP.FieldMachines.ctxOf_restricted,
      `KMeansLP.FieldMachines.colIdxW_mask,
      `KMeansLP.FieldMachines.rowIdxW_mask,
      `KMeansLP.FieldMachines.streamWords_encode,
      `KMeansLP.FieldMachines.maskIndices_eq] do
    unless (← getEnv).contains decl do
      throwError "Unknown declaration {decl} in the axiom check"
    for ax in (← collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
