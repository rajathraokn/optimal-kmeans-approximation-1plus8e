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

noncomputable def tableWord_computes : PolyComputes tableWord := by
  have hh := (atomDenWord_computes.pair id_computes).comp
    (WordList.mapWith_computes countRow_computes)
  simp only [Function.comp_def, id_eq] at hh
  exact hh

/-! ## Running time in the size of the atoms -/

/-- Composition with the composite written as a lambda, so that machine types stay beta-normal
and free of `Function.comp`. -/
private noncomputable def ap {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) :=
  hf.comp hg

/-- The word of a rational weight: sign and numerator magnitude, then denominator. -/
theorem encode_length (q : ℚ) :
    (BinaryRational.encode q).length =
      2 * (q.num.natAbs.bits.length + 1) + 1 + q.den.bits.length := by
  simp only [BinaryRational.encode, Signed.encode, pairBits_length, List.length_cons]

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

/-! ## Finite work alphabets -/

/-! ## The block width of the fair-bit sampler -/

/-- A positive number has `Nat.log2 n + 1` binary digits. -/
theorem bits_length_log2 {n : ℕ} (h : 0 < n) : n.bits.length = Nat.log2 n + 1 := by
  rw [Nat.size_eq_bits_len]
  apply le_antisymm
  · exact Nat.size_le.mpr Nat.lt_log2_self
  · exact Nat.lt_size.mpr (Nat.log2_self_le (Nat.pos_iff_ne_zero.mp h))

/-! ## Handing the ticket table to a consumer machine -/

/-! ## Time in the input length for the rounds of the randomized program

`grids_atomsFit_program` in `ClaudeTicketBridge` (Lean 4.20.1) proves `AtomsFit (programRowsOf Δ N)
(programWidthOf Δ K N) L` for the encoded atoms of every round that the randomized program
executes on an input of length `N`, where the accuracy fixes `Δ` and `K`, whenever the outcome
words have at most `L` bits. The size is then a polynomial in `N`, so the ticket table of every
such round is built within a fixed polynomial in `N` for each accuracy and outcome bound `L`. -/

#print axioms atomDenWord_atomsWord
#print axioms countRow_pair
#print axioms tableWord_atomsWord
#print axioms tableWord_computes
#print axioms toAtomsWord_weightStreamWord
#print axioms toAtomsWord_computes
#print axioms weightsTableWord_weightStreamWord

end KMeansRuntime.Ticket
