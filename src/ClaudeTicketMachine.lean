import ClaudeTicketSource
import ClaudeFieldContext
import OAI.Combinatorics.KMedianRecovery.Encoding.Encode3
import OAI.Combinatorics.KMedianRecovery.Encoding.Reencode
import OAI.Combinatorics.KMedianRecovery.Recovery.Op

/-!
# A binary machine for the integer ticket table

OpenAI's pinned Lean 4.34.1 only. From the encoded atoms of a finite rational law, binary
machines built from the upstream machine library compute the common ticket denominator, the
integer ticket weights and the encoded ticket table of `ClaudeTicketSource`.

Interface words, shared with the sampling track:

* `atomsWord atoms = WordList.encode (atoms.map (fun a => pairBits (BinaryRational.encode a.1, a.2)))`
  for atoms `(weight, outcome word)`;
* `rowsWord rows = WordList.encode (rows.map (fun r => pairBits (r.1.bits, r.2)))`, with OpenAI's
  little-endian `Nat.bits` for the integer ticket weight.

Main results:

* `denWord_encode`, `denWord_computes`: the product of the denominators of an encoded rational
  list, `((qs.map Rat.den).prod).bits`, in polynomial time;
* `atomDenWord_atomsWord`: the same product read from the atom word is `(ticketDenOf atoms).bits`;
* `countRow_pair`: one row step turns the denominator `D` and an atom `(q, out)` into
  `pairBits ((ticketCountOf D q).bits, out)`;
* `tableWord_atomsWord`, `tableWord_computes`: the composed machine maps `atomsWord atoms` to
  `rowsWord (ticketTableOf atoms)`;
* `ticketTableMachine`: the same machine as a polynomial-time multi-stack (TM2) Turing machine
  (`Turing.TM2ComputableInPolyTime atomsWord rowsWord ticketTableOf`).

Running time in the size of the atoms. `AtomsFit S B L atoms` (in `ClaudeTicketSource`) says that
there are at most `S` atoms, that numerators and denominators are below `2 ^ B`, and that outcome
words have at most `L` bits. `ClaudeTicketBridge` proves it on Lean 4.20.1 for the physical round
`orderedRound`, with `S = 8 * (|F| * Δ + 1) ^ 12`.

* `atomsWord_length_le`: the atom word has at most `S * (12 * B + 2 * L + 16)` bits;
* `tableWord_runs`, `ticketTableMachine_runs`: the machine halts with the ticket-table word within
  `ticketTime.eval (S + B + L)` steps, for the fixed polynomial `ticketTime`.

From the project's encoding of the weights. `weightStreamWord atoms` pairs the concatenated
`ratWord`s of the weights (the encoding of `KMeansHistory.ticketDen_bits`) with the word list of
the outcome words.

* `toAtomsWord_weightStreamWord`, `toAtomsWord_computes`: reading the `ratWord` stream with
  `streamWords` and zipping it with the outcome words gives the atom word;
* `weightsTableWord_weightStreamWord`, `weightsTableMachine`: the ticket-table word from the
  project's encoding, in polynomial time;
* `weightStreamWord_length_le`, `weightsTableWord_runs`: within `weightsTime.eval (S + B + L)`
  steps;
* `ticketTableMachine_finite`, `weightsTableMachine_finite`: every stack alphabet is `Bool`.

Time in the input length. `programRowsOf`, `programWidthOf` (in `ClaudeTicketSource`) are the
sizes of the rounds of the randomized program on an input of length `N`, for an accuracy that fixes
the degree `Δ` and the clock width `K`; `grids_atomsFit_program` in `ClaudeTicketBridge` proves
them on Lean 4.20.1.

* `programSize_eval`: their sum with `L` is the polynomial `programSize Δ K L` in `N`;
* `weightsTableWord_runs_program`, `weightsTableMachine_runs_program`,
  `ticketTableMachine_runs_program`: on such a round, the table machines halt with the
  ticket-table word within `(programWeightsTime Δ K L).eval N`, respectively
  `(programTicketTime Δ K L).eval N`, steps;
* `programSizeWith_eval`, `weightsTableMachine_runs_programWith`,
  `ticketTableMachine_runs_programWith`: the same when the outcome bound is `Lp.eval N` for a
  polynomial `Lp`, within `(weightsTime.comp (programSizeWith Δ K Lp)).eval N`, respectively
  `(ticketTime.comp (programSizeWith Δ K Lp)).eval N`, steps.

Interfaces for the sampler.

* `atomDenWord_length`: the denominator word has `Nat.log2 (ticketDenOf atoms) + 1` bits, the
  length of the fair-bit block that the project's `drawBlock` reads in one round;
* `withTableWord`, `withAtomsTableWord`: build the table and run any polynomial-time consumer `g`
  on `pairBits (table word, t)` (`withTableWord_pair`, `withTableWord_computes`), within a
  polynomial in `S * (8 * B + 2 * L + 8)` and `|t|` steps (`withTableWord_runs`).
-/

namespace KMeansRuntime.Ticket
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic

/-! ## Interface words -/

/-- The encoded atoms of a law: weight and outcome word of every atom. -/
def atomsWord (atoms : List (ℚ × List Bool)) : List Bool :=
  WordList.encode (atoms.map (fun a => pairBits (BinaryRational.encode a.1, a.2)))

/-- The encoded ticket table: integer weight and outcome word of every row. -/
def rowsWord (rows : List (ℕ × List Bool)) : List Bool :=
  WordList.encode (rows.map (fun r => pairBits (r.1.bits, r.2)))

/-! ## The common denominator of an encoded rational list -/

/-- The product of the denominators of a word list of OpenAI binary rationals. -/
noncomputable def denWord (x : List Bool) : List Bool :=
  NaturalArray.productWords
    (WordList.mapWith (fun y => discardPrefix (discardPrefix y)) (pairBits ([], x)))

theorem denWord_encode (qs : List ℚ) :
    denWord (WordList.encode (qs.map BinaryRational.encode)) = ((qs.map Rat.den).prod).bits := by
  rw [denWord, WordList.mapWith_encode]
  have e : (qs.map BinaryRational.encode).map
      (fun w => discardPrefix (discardPrefix (pairBits ([], w)))) =
      (qs.map Rat.den).map Nat.bits := by
    simp only [List.map_map, discardPrefix_pairBits, Function.comp_def, BinaryRational.encode]
  rw [e]
  exact NaturalArray.productWords_encode (qs.map Rat.den)

noncomputable def denWord_computes : PolyComputes denWord := by
  have hh := ((const_computes []).pair id_computes).comp
    ((WordList.mapWith_computes (discardPrefix_computes.comp discardPrefix_computes)).comp
      NaturalArray.productWords_computes)
  simp only [Function.comp_def, id_eq] at hh
  exact hh

/-! ## The common denominator of the encoded atoms -/

/-- The product of the denominators of the atom weights, read from the atom word. -/
noncomputable def atomDenWord (x : List Bool) : List Bool :=
  NaturalArray.productWords
    (WordList.mapWith (fun y => discardPrefix (extractPrefix (discardPrefix y))) (pairBits ([], x)))

theorem atomDenWord_atomsWord (atoms : List (ℚ × List Bool)) :
    atomDenWord (atomsWord atoms) = (ticketDenOf atoms).bits := by
  rw [atomDenWord, atomsWord, WordList.mapWith_encode]
  have e : (atoms.map (fun a => pairBits (BinaryRational.encode a.1, a.2))).map
      (fun w => discardPrefix (extractPrefix (discardPrefix (pairBits ([], w))))) =
      ((atoms.map Prod.fst).map Rat.den).map Nat.bits := by
    simp only [List.map_map, discardPrefix_pairBits, extractPrefix_pairBits, Function.comp_def,
      BinaryRational.encode]
  rw [e]
  exact NaturalArray.productWords_encode ((atoms.map Prod.fst).map Rat.den)

noncomputable def atomDenWord_computes : PolyComputes atomDenWord := by
  have hh := ((const_computes []).pair id_computes).comp
    ((WordList.mapWith_computes ((discardPrefix_computes.comp extractPrefix_computes).comp
      discardPrefix_computes)).comp NaturalArray.productWords_computes)
  simp only [Function.comp_def, id_eq] at hh
  exact hh

/-! ## One row of the ticket table -/

/-- One table row from the context `D` and an atom `(q, out)`: the word
`pairBits (D.bits, pairBits (BinaryRational.encode q, out))` becomes
`pairBits ((q.num.natAbs * (D / q.den)).bits, out)`. -/
def countRow (y : List Bool) : List Bool :=
  pairBits ((value (extractPrefix (extractPrefix (discardPrefix y))).tail *
      (value (extractPrefix y) / value (discardPrefix (extractPrefix (discardPrefix y))))).bits,
    discardPrefix (discardPrefix y))

theorem countRow_pair (D : ℕ) (q : ℚ) (out : List Bool) :
    countRow (pairBits (D.bits, pairBits (BinaryRational.encode q, out))) =
      pairBits ((ticketCountOf D q).bits, out) := by
  simp only [countRow, extractPrefix_pairBits, discardPrefix_pairBits, BinaryRational.encode,
    Signed.encode, List.tail_cons, value_bits, ticketCountOf]

noncomputable def countRow_computes : PolyComputes countRow := by
  have hnum := ((discardPrefix_computes.comp extractPrefix_computes).comp
    extractPrefix_computes).comp tail_computes
  have hden := (discardPrefix_computes.comp extractPrefix_computes).comp discardPrefix_computes
  have hcount := NatOps.mul hnum (NatOps.div extractPrefix_computes hden)
  have hh := hcount.pair (discardPrefix_computes.comp discardPrefix_computes)
  simp only [Function.comp_def, value_bits] at hh
  exact hh

/-! ## The ticket table -/

/-- The encoded ticket table from the encoded atoms: the common denominator, then one row step
per atom with the denominator as context. -/
noncomputable def tableWord (x : List Bool) : List Bool :=
  WordList.mapWith countRow (pairBits (atomDenWord x, x))

theorem tableWord_atomsWord (atoms : List (ℚ × List Bool)) :
    tableWord (atomsWord atoms) = rowsWord (ticketTableOf atoms) := by
  rw [tableWord, atomDenWord_atomsWord, atomsWord, WordList.mapWith_encode, rowsWord,
    ticketTableOf, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact countRow_pair _ _ _

/-- With outcomes written as words by any `enc`, the machine returns the ticket table of the
original atoms with encoded outcomes. -/
theorem tableWord_encoded {σ : Type*} (enc : σ → List Bool) (atoms : List (ℚ × σ)) :
    tableWord (atomsWord (atoms.map fun a => (a.1, enc a.2))) =
      rowsWord ((ticketTableOf atoms).map fun r => (r.1, enc r.2)) := by
  rw [tableWord_atomsWord, ticketTableOf_map]

noncomputable def tableWord_computes : PolyComputes tableWord := by
  have hh := (atomDenWord_computes.pair id_computes).comp
    (WordList.mapWith_computes countRow_computes)
  simp only [Function.comp_def, id_eq] at hh
  exact hh

/-- The ticket table of a finite rational law is computed by a polynomial-time multi-stack (TM2)
Turing machine over the binary alphabet, from the atom word to the ticket-table word. -/
noncomputable def ticketTableMachine :
    Turing.TM2ComputableInPolyTime atomsWord rowsWord (ticketTableOf (α := List Bool)) :=
  tableWord_computes.reencode atomsWord rowsWord tableWord_atomsWord

/-! ## Running time in the size of the atoms -/

/-- Composition with the composite written as a lambda, so that machine types stay beta-normal
and free of `Function.comp`. -/
private noncomputable def ap {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) :=
  hf.comp hg

/-- The binary word of a natural number below `2 ^ B` has at most `B` bits. -/
theorem bits_length_le {n B : ℕ} (h : n < 2 ^ B) : n.bits.length ≤ B := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

/-- The word of a rational weight: sign and numerator magnitude, then denominator. -/
theorem encode_length (q : ℚ) :
    (BinaryRational.encode q).length =
      2 * (q.num.natAbs.bits.length + 1) + 1 + q.den.bits.length := by
  simp only [BinaryRational.encode, Signed.encode, pairBits_length, List.length_cons]

/-- The atom word of at most `S` atoms, with numerators and denominators below `2 ^ B` and
outcome words of at most `L` bits, has at most `S * (12 * B + 2 * L + 16)` bits. -/
theorem atomsWord_length_le {S B L : ℕ} {atoms : List (ℚ × List Bool)}
    (h : AtomsFit S B L atoms) : (atomsWord atoms).length ≤ S * (12 * B + 2 * L + 16) := by
  obtain ⟨rows, caps⟩ := h
  have hw : ∀ w ∈ atoms.map (fun a => pairBits (BinaryRational.encode a.1, a.2)),
      w.length ≤ 6 * B + L + 7 := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hn, hd, ho⟩ := caps a ha
    have h1 := bits_length_le hn
    have h2 := bits_length_le hd
    simp only [pairBits_length, encode_length]
    omega
  have hb := WordList.encode_le_bound _ _ hw
  rw [List.length_map] at hb
  rw [atomsWord]
  refine hb.trans (Nat.mul_le_mul rows ?_)
  omega

theorem size_le_square (S B L : ℕ) :
    S * (12 * B + 2 * L + 16) ≤ 16 * (S + B + L + 1) ^ 2 := by
  nlinarith

/-- The step polynomial of the ticket-table machine in the size `S + B + L` of the atoms. -/
noncomputable def ticketTime : Polynomial ℕ :=
  tableWord_computes.time.comp (16 * (Polynomial.X + 1) ^ 2)

theorem ticketTime_eval (n : ℕ) :
    ticketTime.eval n = tableWord_computes.time.eval (16 * (n + 1) ^ 2) := by
  simp only [ticketTime, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- **Ticket table in time polynomial in the size of the atoms.** On the atom word of at most
`S` atoms with numerators and denominators below `2 ^ B` and outcome words of at most `L` bits, the
machine of `tableWord_computes` halts with the ticket-table word within `ticketTime.eval (S + B + L)`
steps, for the fixed polynomial `ticketTime`. -/
noncomputable def tableWord_runs {S B L : ℕ} {atoms : List (ℚ × List Bool)}
    (h : AtomsFit S B L atoms) :
    Turing.TM2OutputsInTime tableWord_computes.program.machine (atomsWord atoms)
      (some (rowsWord (ticketTableOf atoms))) (ticketTime.eval (S + B + L)) := by
  have run := tableWord_computes.outputs (atomsWord atoms)
  rw [tableWord_atomsWord] at run
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  rw [ticketTime_eval]
  exact polynomial_monotone _ ((atomsWord_length_le h).trans (size_le_square S B L))

/-- The same bound for the Turing machine `ticketTableMachine`. -/
noncomputable def ticketTableMachine_runs {S B L : ℕ} {atoms : List (ℚ × List Bool)}
    (h : AtomsFit S B L atoms) :
    Turing.TM2OutputsInTime ticketTableMachine.tm (atomsWord atoms)
      (some (rowsWord (ticketTableOf atoms))) (ticketTime.eval (S + B + L)) :=
  tableWord_runs h

/-! ## From the project's encoding of the weights -/

/-- The project's encoding of the atoms: the `ratWord`s of the weights, concatenated as in
`KMeansHistory.ticketDen_bits` and `orderedRound_expected_bits`, paired with the word list of
the outcome words. -/
def weightStreamWord (atoms : List (ℚ × List Bool)) : List Bool :=
  pairBits (((atoms.map Prod.fst).map KMeansLP.QueryInput.ratWord).flatten,
    WordList.encode (atoms.map Prod.snd))

/-- Reads the weight stream into OpenAI's binary rationals and zips it with the outcome words. -/
noncomputable def toAtomsWord (x : List Bool) : List Bool :=
  WordList.Zip.run (pairBits (KMeansLP.FieldMachines.streamWords KMeansLP.FieldMachines.ratHead
    KMeansLP.FieldMachines.ratTail (extractPrefix x), discardPrefix x))

theorem ratHead_ratWord (q : ℚ) (rest : List Bool) :
    KMeansLP.FieldMachines.ratHead (KMeansLP.QueryInput.ratWord q ++ rest) =
      BinaryRational.encode q := by
  rw [KMeansLP.QueryInput.ratWord_append_bits]
  simp only [KMeansLP.FieldMachines.ratHead, KMeansLP.FieldMachines.hdB, List.head?_cons,
    Option.getD_some, List.tail_cons, extractPrefix_pairBits, discardPrefix_pairBits,
    BinaryRational.encode, Signed.encode]

theorem ratTail_ratWord (q : ℚ) (rest : List Bool) :
    KMeansLP.FieldMachines.ratTail (KMeansLP.QueryInput.ratWord q ++ rest) = rest := by
  rw [KMeansLP.QueryInput.ratWord_append_bits]
  simp only [KMeansLP.FieldMachines.ratTail, List.tail_cons, discardPrefix_pairBits]

/-- The `ratWord` of a weight has `2 * (|num| + |den|) + 3` bits. -/
theorem ratWord_length (q : ℚ) :
    (KMeansLP.QueryInput.ratWord q).length =
      2 * (q.num.natAbs.bits.length + q.den.bits.length) + 3 := by
  have h := KMeansLP.QueryInput.ratWord_append_bits q []
  rw [List.append_nil] at h
  rw [h]
  simp only [pairBits_length, List.length_cons, List.length_nil]
  omega

/-- The stream of `ratWord`s of a list of weights is read into the word list of their binary
rationals. -/
theorem streamWords_ratWords (qs : List ℚ) :
    KMeansLP.FieldMachines.streamWords KMeansLP.FieldMachines.ratHead
        KMeansLP.FieldMachines.ratTail (qs.map KMeansLP.QueryInput.ratWord).flatten =
      WordList.encode (qs.map BinaryRational.encode) :=
  KMeansLP.FieldMachines.streamWords_encode KMeansLP.QueryInput.ratWord BinaryRational.encode
    KMeansLP.FieldMachines.ratHead KMeansLP.FieldMachines.ratTail ratHead_ratWord ratTail_ratWord
    (fun _ => List.cons_ne_nil _ _)
    (fun q => by rw [encode_length, ratWord_length]; omega) qs

theorem zip_atoms (atoms : List (ℚ × List Bool)) :
    (((atoms.map Prod.fst).map BinaryRational.encode).zip (atoms.map Prod.snd)).map pairBits =
      atoms.map (fun a => pairBits (BinaryRational.encode a.1, a.2)) := by
  induction atoms with
  | nil => rfl
  | cons a atoms ih => simp only [List.map_cons, List.zip_cons_cons, ih]

theorem toAtomsWord_weightStreamWord (atoms : List (ℚ × List Bool)) :
    toAtomsWord (weightStreamWord atoms) = atomsWord atoms := by
  rw [toAtomsWord, weightStreamWord, extractPrefix_pairBits, discardPrefix_pairBits,
    streamWords_ratWords, WordList.Zip.run_encode, zip_atoms, atomsWord]

private noncomputable def ratHead_computes : PolyComputes KMeansLP.FieldMachines.ratHead :=
  ((KMeansLP.FieldMachines.hdB_computes id_computes).append
    (tail_computes.comp extractPrefix_computes)).pair
    ((tail_computes.comp discardPrefix_computes).comp extractPrefix_computes)

private noncomputable def ratTail_computes : PolyComputes KMeansLP.FieldMachines.ratTail :=
  (tail_computes.comp discardPrefix_computes).comp discardPrefix_computes

noncomputable def toAtomsWord_computes : PolyComputes toAtomsWord := by
  have hh := ap WordList.Zip.run_computes
    ((KMeansLP.FieldMachines.streamWords_computes ratHead_computes ratTail_computes
      extractPrefix_computes).pair discardPrefix_computes)
  exact hh

/-- The ticket table from the project's encoding of the weights and the outcome words. -/
noncomputable def weightsTableWord (x : List Bool) : List Bool := tableWord (toAtomsWord x)

theorem weightsTableWord_weightStreamWord (atoms : List (ℚ × List Bool)) :
    weightsTableWord (weightStreamWord atoms) = rowsWord (ticketTableOf atoms) := by
  rw [weightsTableWord, toAtomsWord_weightStreamWord, tableWord_atomsWord]

noncomputable def weightsTableWord_computes : PolyComputes weightsTableWord := by
  have hh := ap tableWord_computes toAtomsWord_computes
  exact hh

/-- From the project's encoding of the weights (with the outcome words) to the ticket-table word,
in polynomial time on a multi-stack (TM2) Turing machine over the binary alphabet. -/
noncomputable def weightsTableMachine :
    Turing.TM2ComputableInPolyTime weightStreamWord rowsWord (ticketTableOf (α := List Bool)) :=
  weightsTableWord_computes.reencode weightStreamWord rowsWord weightsTableWord_weightStreamWord

theorem sum_lengths_le (ws : List (List Bool)) (M : ℕ) (cap : ∀ w ∈ ws, w.length ≤ M) :
    (ws.map List.length).sum ≤ ws.length * M := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have h1 := cap w (List.mem_cons_self ..)
    have h2 := ih (fun v hv => cap v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The input of `weightsTableMachine` has at most `S * (8 * B + 2 * L + 8) + 1` bits. -/
theorem weightStreamWord_length_le {S B L : ℕ} {atoms : List (ℚ × List Bool)}
    (h : AtomsFit S B L atoms) :
    (weightStreamWord atoms).length ≤ S * (8 * B + 2 * L + 8) + 1 := by
  obtain ⟨rows, caps⟩ := h
  have hr : ∀ w ∈ (atoms.map Prod.fst).map KMeansLP.QueryInput.ratWord, w.length ≤ 4 * B + 3 := by
    intro w hw
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    obtain ⟨hn, hd, -⟩ := caps a ha
    have h1 := bits_length_le hn
    have h2 := bits_length_le hd
    rw [ratWord_length]
    omega
  have ho : ∀ w ∈ atoms.map Prod.snd, w.length ≤ L := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    exact (caps a ha).2.2
  have hflat : (((atoms.map Prod.fst).map KMeansLP.QueryInput.ratWord).flatten).length ≤
      atoms.length * (4 * B + 3) := by
    rw [List.length_flatten]
    have := sum_lengths_le _ _ hr
    simpa only [List.length_map] using this
  have hout := WordList.encode_le_bound (atoms.map Prod.snd) L ho
  rw [List.length_map] at hout
  rw [weightStreamWord, pairBits_length]
  have hS1 : atoms.length * (4 * B + 3) ≤ S * (4 * B + 3) := Nat.mul_le_mul_right _ rows
  have hS2 : atoms.length * (2 * L + 2) ≤ S * (2 * L + 2) := Nat.mul_le_mul_right _ rows
  nlinarith

/-- The step polynomial of `weightsTableMachine` in the size `S + B + L` of the atoms. -/
noncomputable def weightsTime : Polynomial ℕ :=
  weightsTableWord_computes.time.comp (16 * (Polynomial.X + 1) ^ 2)

/-- **Ticket table from the project's weight encoding, in time polynomial in the size of the
atoms.** -/
noncomputable def weightsTableWord_runs {S B L : ℕ} {atoms : List (ℚ × List Bool)}
    (h : AtomsFit S B L atoms) :
    Turing.TM2OutputsInTime weightsTableWord_computes.program.machine (weightStreamWord atoms)
      (some (rowsWord (ticketTableOf atoms))) (weightsTime.eval (S + B + L)) := by
  have run := weightsTableWord_computes.outputs (weightStreamWord atoms)
  rw [weightsTableWord_weightStreamWord] at run
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  simp only [weightsTime, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  apply polynomial_monotone
  have hl := weightStreamWord_length_le h
  nlinarith

/-! ## Finite work alphabets -/

/-- Every stack of the ticket-table machine has the binary alphabet. The randomized target
`KMeansHistory.RandomizedMetricKMeansTarget` (stated on Lean 4.20.1) asks this of its machine. -/
theorem ticketTableMachine_finite (k : ticketTableMachine.tm.K) :
    Finite (ticketTableMachine.tm.Γ k) := by
  change Finite Bool
  infer_instance

theorem weightsTableMachine_finite (k : weightsTableMachine.tm.K) :
    Finite (weightsTableMachine.tm.Γ k) := by
  change Finite Bool
  infer_instance

/-! ## The block width of the fair-bit sampler -/

theorem ticketDenOf_pos {α : Type*} (atoms : List (ℚ × α)) : 0 < ticketDenOf atoms := by
  unfold ticketDenOf
  induction atoms with
  | nil => simp
  | cons a atoms ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons]
    exact Nat.mul_pos a.1.den_pos ih

/-- A positive number has `Nat.log2 n + 1` binary digits. -/
theorem bits_length_log2 {n : ℕ} (h : 0 < n) : n.bits.length = Nat.log2 n + 1 := by
  rw [Nat.size_eq_bits_len]
  apply le_antisymm
  · exact Nat.size_le.mpr Nat.lt_log2_self
  · exact Nat.lt_size.mpr (Nat.log2_self_le (Nat.pos_iff_ne_zero.mp h))

/-- The denominator word read from the atom word has one bit for every fair bit of a ticket
block: its length is `Nat.log2 (ticketDenOf atoms) + 1`, the number of fair bits that the
project's `drawBlock` reads in one round. Upstream `UnaryTake.takeWords` and `dropWords` cut a
block of exactly this length from a fair-bit tape. -/
theorem atomDenWord_length (atoms : List (ℚ × List Bool)) :
    (atomDenWord (atomsWord atoms)).length = Nat.log2 (ticketDenOf atoms) + 1 := by
  rw [atomDenWord_atomsWord, bits_length_log2 (ticketDenOf_pos atoms)]

/-! ## Handing the ticket table to a consumer machine -/

/-- Builds the ticket-table word from the first component of the input, the project's weight
encoding with the outcome words, and runs `g` on the table paired with the second component of
the input, for example a block or a list of blocks of fair bits. -/
noncomputable def withTableWord (g : List Bool → List Bool) (x : List Bool) : List Bool :=
  g (pairBits (weightsTableWord (extractPrefix x), discardPrefix x))

theorem withTableWord_pair (g : List Bool → List Bool) (atoms : List (ℚ × List Bool))
    (t : List Bool) :
    withTableWord g (pairBits (weightStreamWord atoms, t)) =
      g (pairBits (rowsWord (ticketTableOf atoms), t)) := by
  rw [withTableWord, extractPrefix_pairBits, discardPrefix_pairBits,
    weightsTableWord_weightStreamWord]

noncomputable def withTableWord_computes {g : List Bool → List Bool} (hg : PolyComputes g) :
    PolyComputes (withTableWord g) := by
  have hh := ap hg ((ap weightsTableWord_computes extractPrefix_computes).pair
    discardPrefix_computes)
  exact hh

/-- **Table and consumer in time polynomial in the size of the atoms.** For any polynomial-time
consumer `g` of `pairBits (table word, t)`, the composed machine halts on
`pairBits (weightStreamWord atoms, t)` with `g (pairBits (rowsWord (ticketTableOf atoms), t))`
within the composed polynomial evaluated at `2 * (S * (8 * B + 2 * L + 8) + 1) + 1 + |t|`. -/
noncomputable def withTableWord_runs {g : List Bool → List Bool} (hg : PolyComputes g)
    {S B L : ℕ} {atoms : List (ℚ × List Bool)} (h : AtomsFit S B L atoms) (t : List Bool) :
    Turing.TM2OutputsInTime (withTableWord_computes hg).program.machine
      (pairBits (weightStreamWord atoms, t))
      (some (g (pairBits (rowsWord (ticketTableOf atoms), t))))
      ((withTableWord_computes hg).time.eval (2 * (S * (8 * B + 2 * L + 8) + 1) + 1 + t.length)) := by
  have run := (withTableWord_computes hg).outputs (pairBits (weightStreamWord atoms, t))
  rw [withTableWord_pair] at run
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  apply polynomial_monotone
  have hl := weightStreamWord_length_le h
  simp only [pairBits_length]
  omega

/-- The same composition from the atom word. -/
noncomputable def withAtomsTableWord (g : List Bool → List Bool) (x : List Bool) : List Bool :=
  g (pairBits (tableWord (extractPrefix x), discardPrefix x))

theorem withAtomsTableWord_pair (g : List Bool → List Bool) (atoms : List (ℚ × List Bool))
    (t : List Bool) :
    withAtomsTableWord g (pairBits (atomsWord atoms, t)) =
      g (pairBits (rowsWord (ticketTableOf atoms), t)) := by
  rw [withAtomsTableWord, extractPrefix_pairBits, discardPrefix_pairBits, tableWord_atomsWord]

noncomputable def withAtomsTableWord_computes {g : List Bool → List Bool} (hg : PolyComputes g) :
    PolyComputes (withAtomsTableWord g) := by
  have hh := ap hg ((ap tableWord_computes extractPrefix_computes).pair discardPrefix_computes)
  exact hh

noncomputable def withAtomsTableWord_runs {g : List Bool → List Bool} (hg : PolyComputes g)
    {S B L : ℕ} {atoms : List (ℚ × List Bool)} (h : AtomsFit S B L atoms) (t : List Bool) :
    Turing.TM2OutputsInTime (withAtomsTableWord_computes hg).program.machine
      (pairBits (atomsWord atoms, t))
      (some (g (pairBits (rowsWord (ticketTableOf atoms), t))))
      ((withAtomsTableWord_computes hg).time.eval
        (2 * (S * (12 * B + 2 * L + 16)) + 1 + t.length)) := by
  have run := (withAtomsTableWord_computes hg).outputs (pairBits (atomsWord atoms, t))
  rw [withAtomsTableWord_pair] at run
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  apply polynomial_monotone
  have hl := atomsWord_length_le h
  simp only [pairBits_length]
  omega

/-! ## Time in the input length for the rounds of the randomized program

`grids_atomsFit_program` in `ClaudeTicketBridge` (Lean 4.20.1) proves `AtomsFit (programRowsOf Δ N)
(programWidthOf Δ K N) L` for the encoded atoms of every round that the randomized program
executes on an input of length `N`, where the accuracy fixes `Δ` and `K`, whenever the outcome
words have at most `L` bits. The size is then a polynomial in `N`, so the ticket table of every
such round is built within a fixed polynomial in `N` for each accuracy and outcome bound `L`. -/

/-- `rowWidthOf` with polynomial arguments. -/
noncomputable def rowWidthPoly (u w x y : Polynomial ℕ) : Polynomial ℕ :=
  u*(u*(w + 32*(8*(u+2)*(w+2) + u*(w+8*(u+2)*(w+2)+w) + u + w + 2 + 1) + w) +
      2*((1+u*u)^2+1)^2) +
    (1 + u*(x+y+2*((1+u)^4+1)^2) + (u*(u+1))*(x+y+2*((1+u*(u+1))^4+1)^2))

theorem rowWidthPoly_eval (u w x y : Polynomial ℕ) (N : ℕ) :
    (rowWidthPoly u w x y).eval N = rowWidthOf (u.eval N) (w.eval N) (x.eval N) (y.eval N) := by
  simp only [rowWidthPoly, rowWidthOf, graphWidthOf, nodeWidthOf, trialWidthOf, triggerWidthOf,
    branchWidthOf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_one]

/-- The size `programRowsOf Δ N + programWidthOf Δ K N + L` as a polynomial in `N`. -/
noncomputable def programSize (Δ K L : ℕ) : Polynomial ℕ :=
  8*((Polynomial.X*Polynomial.C Δ+4)*Polynomial.C Δ+1)^12 +
    (rowWidthPoly ((Polynomial.X*Polynomial.C Δ+4)*Polynomial.C Δ)
      (Polynomial.X+Polynomial.C K) (Polynomial.C K) (Polynomial.C K) + 1) + Polynomial.C L

theorem programSize_eval (Δ K L N : ℕ) :
    (programSize Δ K L).eval N = programRowsOf Δ N + programWidthOf Δ K N + L := by
  simp only [programSize, rowWidthPoly_eval, programRowsOf, programWidthOf, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C]

/-- Steps of `weightsTableMachine` on a round of the program, as a polynomial in the input
length `N`. -/
noncomputable def programWeightsTime (Δ K L : ℕ) : Polynomial ℕ :=
  weightsTime.comp (programSize Δ K L)

/-- Steps of `ticketTableMachine` on a round of the program, as a polynomial in the input
length `N`. -/
noncomputable def programTicketTime (Δ K L : ℕ) : Polynomial ℕ :=
  ticketTime.comp (programSize Δ K L)

/-- **Ticket table of a round of the program, in time polynomial in the input length.** If the
encoded atoms have the size `(programRowsOf Δ N, programWidthOf Δ K N, L)` of the rounds of the
program on an input of length `N` (`grids_atomsFit_program` on Lean 4.20.1), the machine of
`weightsTableWord_computes` maps the project's encoding of the weights to the ticket-table word
within `(programWeightsTime Δ K L).eval N` steps. -/
noncomputable def weightsTableWord_runs_program {Δ K L N : ℕ} {atoms : List (ℚ × List Bool)}
    (h : AtomsFit (programRowsOf Δ N) (programWidthOf Δ K N) L atoms) :
    Turing.TM2OutputsInTime weightsTableWord_computes.program.machine (weightStreamWord atoms)
      (some (rowsWord (ticketTableOf atoms))) ((programWeightsTime Δ K L).eval N) := by
  rw [programWeightsTime, Polynomial.eval_comp, programSize_eval]
  exact weightsTableWord_runs h

/-- The same bound for the Turing machine `weightsTableMachine`. -/
noncomputable def weightsTableMachine_runs_program {Δ K L N : ℕ} {atoms : List (ℚ × List Bool)}
    (h : AtomsFit (programRowsOf Δ N) (programWidthOf Δ K N) L atoms) :
    Turing.TM2OutputsInTime weightsTableMachine.tm (weightStreamWord atoms)
      (some (rowsWord (ticketTableOf atoms))) ((programWeightsTime Δ K L).eval N) :=
  weightsTableWord_runs_program h

/-- The same for the atom word and the Turing machine `ticketTableMachine`. -/
noncomputable def ticketTableMachine_runs_program {Δ K L N : ℕ} {atoms : List (ℚ × List Bool)}
    (h : AtomsFit (programRowsOf Δ N) (programWidthOf Δ K N) L atoms) :
    Turing.TM2OutputsInTime ticketTableMachine.tm (atomsWord atoms)
      (some (rowsWord (ticketTableOf atoms))) ((programTicketTime Δ K L).eval N) := by
  rw [programTicketTime, Polynomial.eval_comp, programSize_eval]
  exact ticketTableMachine_runs h

/-- `programRowsOf Δ N + programWidthOf Δ K N + Lp.eval N` as a polynomial in `N`, for an outcome
bound `Lp.eval N` that grows with the input length. -/
noncomputable def programSizeWith (Δ K : ℕ) (Lp : Polynomial ℕ) : Polynomial ℕ :=
  8*((Polynomial.X*Polynomial.C Δ+4)*Polynomial.C Δ+1)^12 +
    (rowWidthPoly ((Polynomial.X*Polynomial.C Δ+4)*Polynomial.C Δ)
      (Polynomial.X+Polynomial.C K) (Polynomial.C K) (Polynomial.C K) + 1) + Lp

theorem programSizeWith_eval (Δ K : ℕ) (Lp : Polynomial ℕ) (N : ℕ) :
    (programSizeWith Δ K Lp).eval N = programRowsOf Δ N + programWidthOf Δ K N + Lp.eval N := by
  simp only [programSizeWith, rowWidthPoly_eval, programRowsOf, programWidthOf,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]

/-- **Ticket table of a round of the program, with outcome words of polynomial length.** If the
encoded atoms have the size `(programRowsOf Δ N, programWidthOf Δ K N, Lp.eval N)`, the Turing
machine `weightsTableMachine` maps the project's encoding of the weights to the ticket-table word
within `(weightsTime.comp (programSizeWith Δ K Lp)).eval N` steps, a fixed polynomial in `N` for
fixed `Δ`, `K` and `Lp`. -/
noncomputable def weightsTableMachine_runs_programWith {Δ K N : ℕ} {Lp : Polynomial ℕ}
    {atoms : List (ℚ × List Bool)}
    (h : AtomsFit (programRowsOf Δ N) (programWidthOf Δ K N) (Lp.eval N) atoms) :
    Turing.TM2OutputsInTime weightsTableMachine.tm (weightStreamWord atoms)
      (some (rowsWord (ticketTableOf atoms))) ((weightsTime.comp (programSizeWith Δ K Lp)).eval N) := by
  rw [Polynomial.eval_comp, programSizeWith_eval]
  exact weightsTableWord_runs h

/-- The same for the atom word and the Turing machine `ticketTableMachine`. -/
noncomputable def ticketTableMachine_runs_programWith {Δ K N : ℕ} {Lp : Polynomial ℕ}
    {atoms : List (ℚ × List Bool)}
    (h : AtomsFit (programRowsOf Δ N) (programWidthOf Δ K N) (Lp.eval N) atoms) :
    Turing.TM2OutputsInTime ticketTableMachine.tm (atomsWord atoms)
      (some (rowsWord (ticketTableOf atoms))) ((ticketTime.comp (programSizeWith Δ K Lp)).eval N) := by
  rw [Polynomial.eval_comp, programSizeWith_eval]
  exact ticketTableMachine_runs h

#print axioms denWord_encode
#print axioms denWord_computes
#print axioms atomDenWord_atomsWord
#print axioms countRow_pair
#print axioms tableWord_atomsWord
#print axioms tableWord_encoded
#print axioms tableWord_computes
#print axioms ticketTableMachine
#print axioms atomsWord_length_le
#print axioms tableWord_runs
#print axioms ticketTableMachine_runs
#print axioms toAtomsWord_weightStreamWord
#print axioms toAtomsWord_computes
#print axioms weightsTableWord_weightStreamWord
#print axioms weightsTableMachine
#print axioms weightStreamWord_length_le
#print axioms weightsTableWord_runs
#print axioms atomDenWord_length
#print axioms withTableWord_pair
#print axioms withTableWord_computes
#print axioms withTableWord_runs
#print axioms withAtomsTableWord_pair
#print axioms withAtomsTableWord_computes
#print axioms withAtomsTableWord_runs
#print axioms ticketTableMachine_finite
#print axioms weightsTableMachine_finite
#print axioms rowWidthPoly_eval
#print axioms programSize_eval
#print axioms weightsTableWord_runs_program
#print axioms weightsTableMachine_runs_program
#print axioms ticketTableMachine_runs_program
#print axioms programSizeWith_eval
#print axioms weightsTableMachine_runs_programWith
#print axioms ticketTableMachine_runs_programWith

end KMeansRuntime.Ticket
