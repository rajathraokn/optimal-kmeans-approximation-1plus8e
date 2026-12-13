import ClaudeThresholdSource
import ClaudeFieldLib
import OAI.Combinatorics.KMedianRecovery.Recovery.BoundOp
import OAI.Combinatorics.KMedianRecovery.Recovery.RawSlices
import OAI.Combinatorics.KMedianRecovery.Recovery.FilterItem
import OAI.Combinatorics.KMedianRecovery.Recovery.Op
import OAI.Combinatorics.KMedianRecovery.Encoding.WordExtras
import OAI.Combinatorics.KMedianRecovery.Recovery.DecisionOps

/-!
# The round threshold cap as a polynomial-time machine (Lean 4.34.1)

`capMachine Δ p q` computes, on the pair word `pairBits (a, gw)` of an active row `a` and a graph
word `gw`, the cap `capWord Δ p q a gw = max Δ (p * deficit / q) + 1` of
`ClaudeThresholdSource.lean` in binary (`capMachine_input`, `capMachine_outputs`). The 4.20.1 bridge
`ClaudeThresholdBridge.lean` proves `pivotThreshold (p / q) x.active G * Δ < r ↔ capWord … ≤ r` for
the active row and the graph layout of a state and a graph (`capWord_spec`).

The machine is assembled from smaller machines, each typed by the explicit function it computes:

* `countAndMachine`: AND of two rows and count of the set bits (`countAnd_word`, `countAnd_list`);
* `termMachine`: cut row `i` of the graph word (drop `|a| * i`, take `|a|`), AND with `a`, count,
  subtract from `Δ`, mask by the active bit `a_i` and by the row lying inside the graph word;
* `deficitMachine`: zip the bits of `a` with their indices, map `termMachine`, sum;
* `quotMachine`: multiply by `p`, divide by `q`; `capMachine`: max with `Δ`, add `1`;
* `capStateMachine`: the same cap on `pairBits (N.bits, pairBits (w, gw))`, with the active row
  `w.take N` cut out of the state word `w` (`N = m * Δ`; `activeRow m Δ w = w.take (m * Δ)`).

The chunked deficit of the source (`chunks`, `recRows`) is turned into the row-index form computed
by the machine by `deficit_eq_idx`.
-/

namespace KMeansRuntime.Threshold
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansRuntime.Branch KMeansLP.FieldMachines

/-! ## The deficit by row indices -/

/-- Row `i` of the graph word `gw` for the active row `a`: `|a|` bits from position `|a| * i`. -/
def thrRow (a gw : List Bool) (i : ℕ) : List Bool := (gw.drop (a.length * i)).take a.length

/-- The term of source `i` with active bit `b`: `Δ` minus the number of active recipients in row
`i`, when `b` is set and row `i` starts inside the graph word, and `0` otherwise. -/
def thrTerm (Δ : ℕ) (a gw : List Bool) (x : Bool × ℕ) : ℕ :=
  if (x.1 && decide (a.length * x.2 < gw.length)) = true then
    Δ - countRow (andRow a (thrRow a gw x.2)) else 0

/-- The deficit, by row indices: the sum of the terms of the pairs `(a_i, i)`, `i < |a|`. -/
def deficitIdx (Δ : ℕ) (a gw : List Bool) : ℕ :=
  ((a.zip (List.range a.length)).map (thrTerm Δ a gw)).sum

theorem chunksAux_fuel {L : ℕ} (hL : 0 < L) : ∀ (f g : ℕ) (v : List Bool),
    v.length ≤ f → v.length ≤ g → chunksAux L f v = chunksAux L g v
  | 0, g, v, hf, _ => by
    have hv : v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf)
    subst hv
    cases g <;> rfl
  | f + 1, g, [], _, _ => by cases g <;> rfl
  | f + 1, g, b :: v, hf, hg => by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
    simp only [chunksAux]
    congr 1
    apply chunksAux_fuel hL f g
    · simp only [List.length_drop, List.length_cons] at hf ⊢
      omega
    · simp only [List.length_drop, List.length_cons] at hg ⊢
      omega

/-- One block of `chunks`. -/
theorem chunks_cons {L : ℕ} (hL : 0 < L) (b : Bool) (v : List Bool) :
    chunks L (b :: v) = (b :: v).take L :: chunks L ((b :: v).drop L) := by
  unfold chunks
  rw [List.length_cons, chunksAux]
  congr 1
  apply chunksAux_fuel hL
  · simp only [List.length_drop, List.length_cons]
    omega
  · exact le_rfl

theorem thrTerm_zero (Δ : ℕ) (a : List Bool) (b c : Bool) (w : List Bool) :
    thrTerm Δ a (c :: w) (b, 0) = if b = true then Δ - countRow (andRow a ((c :: w).take a.length)) else 0 := by
  unfold thrTerm thrRow
  simp only [Nat.mul_zero, List.drop_zero, List.length_cons, Nat.zero_lt_succ, decide_true,
    Bool.and_true]

theorem thrTerm_succ (Δ : ℕ) (a w : List Bool) (b : Bool) (i : ℕ) :
    thrTerm Δ a w (b, i + 1) = thrTerm Δ a (w.drop a.length) (b, i) := by
  unfold thrTerm thrRow
  simp only [List.length_drop, List.drop_drop]
  have e1 : a.length * (i + 1) = a.length + a.length * i := by rw [Nat.mul_succ, Nat.add_comm]
  have e2 : decide (a.length + a.length * i < w.length) =
      decide (a.length * i < w.length - a.length) := by
    apply decide_eq_decide.mpr
    omega
  rw [e1, e2]

/-- The deficit of the recipient rows of `chunks`, by row indices, for any bit list `bs` in place of
the active bits (`a` stays the mask of the recipient rows). -/
theorem zipWith_chunks (Δ : ℕ) (a : List Bool) (hL : 0 < a.length) : ∀ (bs w : List Bool),
    (List.zipWith (fun ah r => if ah = true then Δ - countRow r else 0) bs
        ((chunks a.length w).map (andRow a))).sum =
      ((bs.zip (List.range bs.length)).map (thrTerm Δ a w)).sum
  | [], w => by simp
  | b :: bs, [] => by
    have h0 : chunks a.length ([] : List Bool) = [] := rfl
    rw [h0, List.map_nil, List.zipWith_nil_right, List.sum_nil]
    symm
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    unfold thrTerm
    simp
  | b :: bs, c :: w => by
    rw [chunks_cons hL, List.map_cons, List.zipWith_cons_cons, List.sum_cons,
      zipWith_chunks Δ a hL bs ((c :: w).drop a.length), List.length_cons, List.range_succ_eq_map,
      List.zip_cons_cons, List.map_cons, List.sum_cons, List.zip_map_right, List.map_map,
      thrTerm_zero]
    congr 2
    apply List.map_congr_left
    rintro ⟨b', i⟩ _
    exact (thrTerm_succ Δ a (c :: w) b' i).symm

/-- **The deficit by row indices.** The deficit of the recipient rows `recRows a (chunks |a| gw)`
is the sum, over `i < |a|`, of the term of the pair `(a_i, i)`. -/
theorem deficit_eq_idx (Δ : ℕ) (a gw : List Bool) :
    deficit Δ a (recRows a (chunks a.length gw)) = deficitIdx Δ a gw := by
  rcases Nat.eq_zero_or_pos a.length with h0 | hL
  · have ha : a = [] := List.eq_nil_of_length_eq_zero h0
    subst ha
    rfl
  · exact zipWith_chunks Δ a hL a gw

/-! ## Machine plumbing -/

/-- Transports a machine along a pointwise equality of the functions it computes (the program and
the time polynomial are unchanged). -/
noncomputable def thrRetype {f g : List Bool → List Bool} (h : PolyComputes f)
    (e : ∀ x, f x = g x) : PolyComputes g :=
  cast (congrArg PolyComputes (funext e)) h

/-- Composition, first `hf` then `hg`, typed by the explicit composite. -/
noncomputable def thrAp {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) :=
  hf.comp hg

/-- The identity machine, typed by the explicit identity function. -/
noncomputable def thrId : PolyComputes (fun x => x) :=
  thrRetype id_computes (fun _ => rfl)

/-! ## Counting the active recipients of one row -/

/-- The test applied by `filterWith` to a zipped pair of single-bit words: both bits are set. -/
theorem bothBits_pair (b c : Bool) :
    (hdB (extractPrefix (discardPrefix (pairBits ([], pairBits ([b], [c]))))) &&
      hdB (discardPrefix (discardPrefix (pairBits ([], pairBits ([b], [c])))))) = (b && c) := by
  rw [discardPrefix_pairBits, extractPrefix_pairBits, discardPrefix_pairBits]
  rfl

/-- Keeping the zipped pairs with both bits set counts `andRow`. -/
theorem countAnd_list (u v : List Bool) :
    ((List.map pairBits ((u.map fun b => [b]).zip (v.map fun b => [b]))).filter
        (fun w => hdB (extractPrefix (discardPrefix (pairBits ([], w)))) &&
          hdB (discardPrefix (discardPrefix (pairBits ([], w)))))).length =
      countRow (andRow u v) := by
  induction u generalizing v with
  | nil => rfl
  | cons b u ih =>
    cases v with
    | nil => rfl
    | cons c v =>
      have e : andRow (b :: u) (c :: v) = (b && c) :: andRow u v := rfl
      rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.map_cons, List.filter_cons,
        bothBits_pair, e]
      cases (b && c)
      · rw [ite_eq_right Bool.false_ne_true]
        exact ih v
      · rw [ite_eq_left rfl, List.length_cons]
        exact congrArg (· + 1) (ih v)

/-- The word computation of `countAndMachine`. -/
theorem countAnd_word (u v : List Bool) :
    WordList.lengthBits (WordList.filterWith
        (fun x => hdB (extractPrefix (discardPrefix x)) && hdB (discardPrefix (discardPrefix x)))
        (pairBits ([], WordList.Zip.run (pairBits (explode u, explode v))))) =
      (countRow (andRow u v)).bits := by
  rw [explode_eq, explode_eq, WordList.Zip.run_encode, WordList.filterWith_encode,
    WordList.lengthBits_encode, countAnd_list]

/-- **AND and count.** On the pair word of `u` and `v`, the number of positions where both are set,
in binary: zip the single bits, keep the pairs with both bits set, take the length. -/
noncomputable abbrev countAndMachine :
    PolyComputes (fun z => (countRow (andRow (extractPrefix z) (discardPrefix z))).bits) := by
  have hP := (hdB_computes (thrAp extractPrefix_computes discardPrefix_computes)).and
    (hdB_computes (thrAp discardPrefix_computes discardPrefix_computes))
  have hZ := thrAp WordList.Zip.run_computes
    ((explode_computes extractPrefix_computes).pair (explode_computes discardPrefix_computes))
  exact thrRetype
    (thrAp WordList.lengthBits_computes
      (thrAp (WordList.filterWith_computes hP) ((const_computes []).pair hZ)))
    (fun z => countAnd_word (extractPrefix z) (discardPrefix z))

/-! ## The term of one source -/

/-- **One term.** On the word `pairBits (pairBits (a, gw), pairBits ([b], i))`, the term
`thrTerm Δ a gw (b, i)` in binary: cut row `i` out of `gw` (drop `|a| * i`, take `|a|`), AND it with
`a` and count, subtract from `Δ`, and mask by the active bit and by the row lying inside `gw`. -/
noncomputable abbrev termMachine (Δ : ℕ) :
    PolyComputes (fun z => (thrTerm Δ (extractPrefix (extractPrefix z))
      (discardPrefix (extractPrefix z))
      (hdB (extractPrefix (discardPrefix z)), value (discardPrefix (discardPrefix z)))).bits) := by
  have hA := thrAp extractPrefix_computes extractPrefix_computes
  have hW := thrAp discardPrefix_computes extractPrefix_computes
  have hB := thrAp extractPrefix_computes discardPrefix_computes
  have hI := thrAp discardPrefix_computes discardPrefix_computes
  have hL := thrAp UnaryResources.lengthBits_computes hA
  have hO := NatOps.mul hL hI
  have hC := (hdB_computes hB).and (NatOps.lt hO (thrAp UnaryResources.lengthBits_computes hW))
  have hR := thrAp RawTake.run_computes (hL.pair (thrAp RawDrop.run_computes (hO.pair hW)))
  have hV := NatOps.sub (const_computes Δ.bits) (thrAp countAndMachine (hA.pair hR))
  exact thrRetype (hC.cond hV (const_computes (0 : ℕ).bits)) (fun z => by
    simp only [UnaryResources.lengthBits_eq, value_bits, RawDrop.run_encode, RawTake.run_pack,
      extractPrefix_pairBits, discardPrefix_pairBits, thrTerm, thrRow]
    split_ifs <;> rfl)

/-- The term machine on a pair word built by the deficit machine. -/
theorem term_pair (Δ : ℕ) (y : List Bool) (b : Bool) (i : ℕ) :
    (thrTerm Δ (extractPrefix (extractPrefix (pairBits (y, pairBits ([b], i.bits)))))
        (discardPrefix (extractPrefix (pairBits (y, pairBits ([b], i.bits)))))
        (hdB (extractPrefix (discardPrefix (pairBits (y, pairBits ([b], i.bits))))),
          value (discardPrefix (discardPrefix (pairBits (y, pairBits ([b], i.bits))))))).bits =
      (thrTerm Δ (extractPrefix y) (discardPrefix y) (b, i)).bits := by
  rw [extractPrefix_pairBits, discardPrefix_pairBits, extractPrefix_pairBits,
    discardPrefix_pairBits, value_bits]
  rfl

/-! ## The deficit, the cap -/

/-- **The deficit.** On the pair word of `a` and `gw`, `deficitIdx Δ a gw` in binary: zip the bits
of `a` with their indices, map every pair to its term, sum. -/
noncomputable abbrev deficitMachine (Δ : ℕ) :
    PolyComputes (fun y => (deficitIdx Δ (extractPrefix y) (discardPrefix y)).bits) := by
  have hE := explode_computes extractPrefix_computes
  have hItems := thrAp WordList.Zip.run_computes (hE.pair (thrAp WordList.Indices.run_computes hE))
  exact thrRetype
    (thrAp NaturalArray.sumWords_computes
      (thrAp (WordList.mapWith_computes (termMachine Δ)) (thrId.pair hItems)))
    (fun y => by
      unfold deficitIdx
      rw [← NaturalArray.sumWords_encode, NaturalArray.encode, explode_eq,
        WordList.Indices.run_encode, WordList.Zip.run_encode, WordList.mapWith_encode,
        List.length_map, List.zip_map, List.map_map, List.map_map, List.map_map]
      refine congrArg (fun l => NaturalArray.sumWords (WordList.encode l))
        (List.map_congr_left ?_)
      rintro ⟨b, i⟩ _
      exact term_pair Δ y b i)

/-- `p * deficit / q` in binary. -/
noncomputable abbrev quotMachine (Δ p q : ℕ) :
    PolyComputes (fun y => (p * deficitIdx Δ (extractPrefix y) (discardPrefix y) / q).bits) :=
  thrRetype
    (NatOps.div (NatOps.mul (const_computes p.bits) (deficitMachine Δ)) (const_computes q.bits))
    (fun _ => by simp only [value_bits])

/-- **The round threshold cap machine.** On the pair word of the active row `a` and the graph word
`gw`, the cap `capWord Δ p q a gw = max Δ (p * deficit / q) + 1` in binary. -/
noncomputable abbrev capMachine (Δ p q : ℕ) :
    PolyComputes (fun y => (capWord Δ p q (extractPrefix y) (discardPrefix y)).bits) :=
  thrRetype
    (NatOps.add
      ((NatOps.le (const_computes Δ.bits) (quotMachine Δ p q)).cond (quotMachine Δ p q)
        (const_computes Δ.bits))
      (const_computes (1 : ℕ).bits))
    (fun y => by
      rw [capWord, thresholdCap, deficit_eq_idx]
      simp only [value_bits]
      generalize p * deficitIdx Δ (extractPrefix y) (discardPrefix y) / q = X
      by_cases h : Δ ≤ X
      · rw [ite_eq_left (decide_eq_true h), value_bits, Nat.max_eq_right h]
      · rw [ite_eq_right (fun hc => h (of_decide_eq_true hc)), value_bits,
          Nat.max_eq_left (Nat.not_le.mp h).le])

/-- **The pair lemma.** On the pair word of `a` and `gw`, `capMachine` computes `capWord Δ p q a gw`. -/
theorem capMachine_input (Δ p q : ℕ) (a gw : List Bool) :
    capWord Δ p q (extractPrefix (pairBits (a, gw))) (discardPrefix (pairBits (a, gw))) =
      capWord Δ p q a gw := by
  rw [extractPrefix_pairBits, discardPrefix_pairBits]

/-- **The polynomial-time run on the pair input.** The Turing machine of `capMachine Δ p q`, on the
pair word of `a` and `gw`, outputs `capWord Δ p q a gw` in binary within its time polynomial
evaluated at the input length. -/
noncomputable def capMachine_outputs (Δ p q : ℕ) (a gw : List Bool) :
    Turing.TM2OutputsInTime (capMachine Δ p q).program.machine (pairBits (a, gw))
      (some (capWord Δ p q a gw).bits)
      ((capMachine Δ p q).time.eval (pairBits (a, gw)).length) :=
  cast (by simp only [capMachine_input]) ((capMachine Δ p q).outputs (pairBits (a, gw)))

/-! ## The cap from the state word -/

/-- **The cap from the state word.** On the word `pairBits (N.bits, pairBits (w, gw))`, the cap of
the active row `w.take N` and the graph word `gw`, in binary. For the state word `w = stateWord x` of
a state with `m` facilities and `N = m * Δ`, `w.take N` is `activeRow m Δ w` (`capStateMachine_input`). -/
noncomputable abbrev capStateMachine (Δ p q : ℕ) :
    PolyComputes (fun y => (capWord Δ p q
      ((extractPrefix (discardPrefix y)).take (value (extractPrefix y)))
      (discardPrefix (discardPrefix y))).bits) :=
  thrRetype
    (thrAp (capMachine Δ p q)
      ((thrAp RawTake.run_computes
          ((NatOps.add extractPrefix_computes (const_computes (0 : ℕ).bits)).pair
            (thrAp extractPrefix_computes discardPrefix_computes))).pair
        (thrAp discardPrefix_computes discardPrefix_computes)))
    (fun _ => by
      simp only [value_bits, Nat.add_zero, RawTake.run_pack, extractPrefix_pairBits,
        discardPrefix_pairBits])

/-- The input lemma of `capStateMachine`: on `pairBits (N.bits, pairBits (w, gw))` it computes
`capWord Δ p q (w.take N) gw`. -/
theorem capStateMachine_input (Δ p q N : ℕ) (w gw : List Bool) :
    capWord Δ p q
        ((extractPrefix (discardPrefix (pairBits (N.bits, pairBits (w, gw))))).take
          (value (extractPrefix (pairBits (N.bits, pairBits (w, gw))))))
        (discardPrefix (discardPrefix (pairBits (N.bits, pairBits (w, gw))))) =
      capWord Δ p q (w.take N) gw := by
  simp only [extractPrefix_pairBits, discardPrefix_pairBits, value_bits]

/-- The run of `capStateMachine` on `pairBits (N.bits, pairBits (w, gw))`: it outputs
`capWord Δ p q (w.take N) gw` in binary within its time polynomial of the input length. -/
noncomputable def capStateMachine_outputs (Δ p q N : ℕ) (w gw : List Bool) :
    Turing.TM2OutputsInTime (capStateMachine Δ p q).program.machine
      (pairBits (N.bits, pairBits (w, gw))) (some (capWord Δ p q (w.take N) gw).bits)
      ((capStateMachine Δ p q).time.eval (pairBits (N.bits, pairBits (w, gw))).length) :=
  cast (by simp only [capStateMachine_input])
    ((capStateMachine Δ p q).outputs (pairBits (N.bits, pairBits (w, gw))))

#print axioms thrRow
#print axioms thrTerm
#print axioms deficitIdx
#print axioms chunksAux_fuel
#print axioms chunks_cons
#print axioms thrTerm_zero
#print axioms thrTerm_succ
#print axioms zipWith_chunks
#print axioms deficit_eq_idx
#print axioms thrRetype
#print axioms thrAp
#print axioms thrId
#print axioms bothBits_pair
#print axioms countAnd_list
#print axioms countAnd_word
#print axioms countAndMachine
#print axioms termMachine
#print axioms term_pair
#print axioms deficitMachine
#print axioms quotMachine
#print axioms capMachine
#print axioms capMachine_input
#print axioms capMachine_outputs
#print axioms capStateMachine
#print axioms capStateMachine_input
#print axioms capStateMachine_outputs

end KMeansRuntime.Threshold
