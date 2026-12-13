import RandomRoundWork
import RandomizedMeter

/-!
# Bit operations of the ticket scan

`KMeansHistory.countedTicketAt` charges one unit for every row of a ticket table that the
interval lookup `ticketAt` visits. This file refines that charge to single-bit operations.

Model. A number is a little-endian word `List Bool` (`value`). Leading zero bits are allowed
and the empty word is zero. The two word operations of the scan are carried out by the two
bit-serial routines written out below.

* `lessThan t w` is a ripple comparator. It evaluates one `ltCell` (three input bits, one output
  bit) for every bit position of the longer of the two words.
* `subtract t w` is a ripple-borrow subtractor. It evaluates one `subCell` (three input bits, two
  output bits) for every bit position of the ticket register, and returns a word of the same
  width as the ticket.

The second component of each routine is the number of cell evaluations. `scan` is the interval
lookup written with these two routines, and its second component is the total number of cell
evaluations.

What is not claimed. This is a count of bit operations of the routines in this file. It is
not a theorem about a Turing machine: moving between rows, finding the ends of the words and
writing the answer are not charged, and no machine model is defined here.
-/

namespace KMeansHistory
namespace TicketBits

variable {σ : Type*}

/-! ## Binary words -/

/-- Value of a little-endian binary word. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * value bs

theorem value_lt (bs : List Bool) : value bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [value]
  | cons b bs ih =>
    rw [value, List.length_cons, pow_succ]
    split <;> omega

theorem value_append (as bs : List Bool) :
    value (as ++ bs) = value as + 2 ^ as.length * value bs := by
  induction as with
  | nil => simp [value]
  | cons a as ih =>
    simp only [List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

/-- `Nat.bits` is the canonical word of a number. Zero is the empty word. -/
theorem value_bits (n : ℕ) : value (Nat.bits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · by_cases hm : m = 0
      · subst hm
        simp [value]
      · rw [Nat.bit0_bits m hm, value, ih m (by omega), if_neg Bool.false_ne_true]
        omega
    · rw [Nat.bit1_bits, value, ih m (by omega), if_pos rfl]
      omega

theorem bits_length_le {n k : ℕ} (h : n < 2 ^ k) : (Nat.bits n).length ≤ k := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

/-! ## The comparator -/

/-- One comparator cell. `flag` records that the part of the first word below the current
position is strictly smaller than the same part of the second word. -/
def ltCell (a b flag : Bool) : Bool := if a = b then flag else b

/-- The comparator after the first word has ended. One cell for each remaining bit. -/
def lessTail : List Bool → Bool → Bool × ℕ
  | [], flag => (flag, 0)
  | b :: bs, flag =>
    let rest := lessTail bs (ltCell false b flag)
    (rest.1, rest.2 + 1)

/-- Bit-serial comparison from the least significant bit. The second component counts the
comparator cells that were evaluated. -/
def lessThan : List Bool → List Bool → Bool → Bool × ℕ
  | [], bs, flag => lessTail bs flag
  | a :: as, bs, flag =>
    let rest := lessThan as bs.tail (ltCell a (bs.headD false) flag)
    (rest.1, rest.2 + 1)

theorem lessTail_spec (bs : List Bool) (flag : Bool) :
    ((lessTail bs flag).1 = true ↔ 0 < value bs + (if flag then 1 else 0)) ∧
    (lessTail bs flag).2 = bs.length := by
  induction bs generalizing flag with
  | nil => cases flag <;> simp [lessTail, value]
  | cons b bs ih =>
    obtain ⟨answer, work⟩ := ih (ltCell false b flag)
    constructor
    · simp only [lessTail]
      rw [answer]
      cases b <;> cases flag <;> simp [ltCell, value]
    · simp only [lessTail, work, List.length_cons]

theorem lessThan_spec (as bs : List Bool) (flag : Bool) :
    ((lessThan as bs flag).1 = true ↔ value as < value bs + (if flag then 1 else 0)) ∧
    (lessThan as bs flag).2 = max as.length bs.length := by
  induction as generalizing bs flag with
  | nil =>
    obtain ⟨answer, work⟩ := lessTail_spec bs flag
    exact ⟨by simpa only [lessThan, value] using answer, by simp [lessThan, work]⟩
  | cons a as ih =>
    obtain ⟨answer, work⟩ := ih bs.tail (ltCell a (bs.headD false) flag)
    constructor
    · simp only [lessThan]
      rw [answer]
      cases bs with
      | nil => cases a <;> cases flag <;> simp [ltCell, value]
      | cons b bs => cases a <;> cases b <;> cases flag <;> simp [ltCell, value] <;> omega
    · simp only [lessThan, work, List.length_cons]
      cases bs with
      | nil => simp only [List.tail_nil, List.length_nil]; omega
      | cons b bs => simp only [List.tail_cons, List.length_cons]; omega

/-- The comparator decides `value t < value w` for all words, of any two lengths. -/
theorem lessThan_iff (t w : List Bool) : (lessThan t w false).1 = true ↔ value t < value w := by
  have h := (lessThan_spec t w false).1
  simpa using h

theorem lessThan_cost (t w : List Bool) : (lessThan t w false).2 = max t.length w.length :=
  (lessThan_spec t w false).2

/-! ## The subtractor -/

/-- One full-subtractor cell: the difference bit and the outgoing borrow. -/
def subCell (a b borrow : Bool) : Bool × Bool :=
  ((a != b) != borrow, (!a && (b || borrow)) || (b && borrow))

/-- Ripple-borrow subtraction on the register of the first word. The result has the width of
the first word, and the second component counts the subtractor cells that were evaluated. -/
def subtract : List Bool → List Bool → Bool → List Bool × ℕ
  | [], _, _ => ([], 0)
  | a :: as, bs, borrow =>
    let cell := subCell a (bs.headD false) borrow
    let rest := subtract as bs.tail cell.2
    (cell.1 :: rest.1, rest.2 + 1)

theorem subtract_spec (as bs : List Bool) (borrow : Bool)
    (fits : value bs + (if borrow then 1 else 0) ≤ value as) :
    value (subtract as bs borrow).1 + value bs + (if borrow then 1 else 0) = value as := by
  induction as generalizing bs borrow with
  | nil =>
    simp only [value] at fits
    simp only [subtract, value]
    omega
  | cons a as ih =>
    cases bs with
    | nil =>
      have step := ih [] (subCell a false borrow).2
      cases a <;> cases borrow <;> simp [subCell, subtract, value] at fits step ⊢ <;> omega
    | cons b bs =>
      have step := ih bs (subCell a b borrow).2
      cases a <;> cases b <;> cases borrow <;>
        simp [subCell, subtract, value] at fits step ⊢ <;> omega

theorem subtract_length (as bs : List Bool) (borrow : Bool) :
    (subtract as bs borrow).1.length = as.length := by
  induction as generalizing bs borrow with
  | nil => rfl
  | cons a as ih => simp only [subtract, List.length_cons, ih]

theorem subtract_cost (as bs : List Bool) (borrow : Bool) :
    (subtract as bs borrow).2 = as.length := by
  induction as generalizing bs borrow with
  | nil => rfl
  | cons a as ih => simp only [subtract, ih, List.length_cons]

/-- The subtractor is exact whenever the scan calls it, for words of any two lengths. -/
theorem subtract_value (t w : List Bool) (h : value w ≤ value t) :
    value (subtract t w false).1 = value t - value w := by
  have e := subtract_spec t w false (by simpa using h)
  simp at e
  omega

/-! ## The scan -/

/-- The interval lookup on binary words. Each visited row costs one comparison. A row that is
passed costs one subtraction as well. The second component is the number of evaluated cells. -/
def scan : List (List Bool × σ) → List Bool → Option σ × ℕ
  | [], _ => (none, 0)
  | (w, x) :: rows, t =>
    let test := lessThan t w false
    if test.1 then (some x, test.2)
    else
      let diff := subtract t w false
      let rest := scan rows diff.1
      (rest.1, test.2 + diff.2 + rest.2)

/-- The numerical table that a table of binary words stands for. -/
def decode (rows : List (List Bool × σ)) : List (ℕ × σ) :=
  rows.map fun r => (value r.1, r.2)

theorem scan_hit (w : List Bool) (x : σ) (rows : List (List Bool × σ)) (t : List Bool)
    (h : value t < value w) :
    scan ((w, x) :: rows) t = (some x, max t.length w.length) := by
  have test := (lessThan_iff t w).mpr h
  simp [scan, test, lessThan_cost]

theorem scan_miss (w : List Bool) (x : σ) (rows : List (List Bool × σ)) (t : List Bool)
    (h : ¬value t < value w) :
    scan ((w, x) :: rows) t =
      ((scan rows (subtract t w false).1).1,
        max t.length w.length + t.length + (scan rows (subtract t w false).1).2) := by
  have test : (lessThan t w false).1 = false := by
    simpa using (not_congr (lessThan_iff t w)).mpr h
  simp [scan, test, lessThan_cost, subtract_cost]

/-- The bit-level scan returns exactly `ticketAt`, on every table and every ticket word. -/
theorem scan_eq_ticketAt (rows : List (List Bool × σ)) (t : List Bool) :
    (scan rows t).1 = ticketAt (decode rows) (value t) := by
  induction rows generalizing t with
  | nil => rfl
  | cons r rows ih =>
    obtain ⟨w, x⟩ := r
    change _ = ticketAt ((value w, x) :: decode rows) (value t)
    by_cases h : value t < value w
    · rw [scan_hit w x rows t h]
      simp [ticketAt, h]
    · rw [scan_miss w x rows t h, ih, subtract_value t w (by omega)]
      simp [ticketAt, h]

theorem scan_eq_countedTicketAt (rows : List (List Bool × σ)) (t : List Bool) :
    (scan rows t).1 = (countedTicketAt (decode rows) (value t)).1 := by
  rw [(countedTicketAt_spec _ _).1, scan_eq_ticketAt]

/-- Word-level charge. `countedTicketAt` counts the visited rows. Each of them costs at most one
comparison of `max t.length W` cells and one subtraction of `t.length` cells. -/
theorem scan_word_charge (rows : List (List Bool × σ)) (t : List Bool) (W : ℕ)
    (width : ∀ r ∈ rows, r.1.length ≤ W) :
    (scan rows t).2 ≤
      (countedTicketAt (decode rows) (value t)).2 * (max t.length W + t.length) := by
  induction rows generalizing t with
  | nil => simp [scan]
  | cons r rows ih =>
    obtain ⟨w, x⟩ := r
    have narrow : w.length ≤ W := width (w, x) (List.mem_cons_self ..)
    change _ ≤ (countedTicketAt ((value w, x) :: decode rows) (value t)).2 * _
    by_cases h : value t < value w
    · rw [scan_hit w x rows t h]
      simp only [countedTicketAt, h, if_true, one_mul]
      omega
    · have rest := ih (subtract t w false).1 (fun r hr => width r (List.mem_cons_of_mem _ hr))
      rw [subtract_length, subtract_value t w (by omega)] at rest
      have first : max t.length w.length + t.length ≤ max t.length W + t.length := by omega
      rw [scan_miss w x rows t h]
      simp only [countedTicketAt, h, if_false]
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add first rest

theorem scan_visits_le (rows : List (List Bool × σ)) (t : List Bool) :
    (countedTicketAt (decode rows) (value t)).2 ≤ rows.length := by
  have h := random_ticket_scan ((decode rows).map Prod.fst) (value t)
  rw [List.length_map] at h
  rw [(countedTicketAt_spec _ _).2]
  exact h.trans (by simp [decode])

/-- Polynomial bound in the table length, the width of the ticket word and the width of the
row weights. -/
theorem scan_bit_bound (rows : List (List Bool × σ)) (t : List Bool) (W : ℕ)
    (width : ∀ r ∈ rows, r.1.length ≤ W) :
    (scan rows t).2 ≤ rows.length * (2 * t.length + W) :=
  calc (scan rows t).2
      ≤ (countedTicketAt (decode rows) (value t)).2 * (max t.length W + t.length) :=
        scan_word_charge rows t W width
    _ ≤ rows.length * (max t.length W + t.length) :=
        Nat.mul_le_mul_right _ (scan_visits_le rows t)
    _ ≤ rows.length * (2 * t.length + W) := Nat.mul_le_mul_left _ (by omega)

/-- The same count against the actual size of the table: twice the ticket width for each row,
plus the total number of weight bits. -/
theorem scan_bit_linear (rows : List (List Bool × σ)) (t : List Bool) :
    (scan rows t).2 ≤ 2 * rows.length * t.length + (rows.map fun r => r.1.length).sum := by
  induction rows generalizing t with
  | nil => simp [scan]
  | cons r rows ih =>
    obtain ⟨w, x⟩ := r
    have expand : 2 * (rows.length + 1) * t.length =
        2 * rows.length * t.length + 2 * t.length := by ring
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [expand]
    by_cases h : value t < value w
    · rw [scan_hit w x rows t h]
      simp only
      omega
    · have rest := ih (subtract t w false).1
      rw [subtract_length] at rest
      rw [scan_miss w x rows t h]
      simp only
      omega

/-- A row of weight zero is never returned. It still costs one comparison and one subtraction. -/
theorem scan_zero_weight (w : List Bool) (x : σ) (rows : List (List Bool × σ)) (t : List Bool)
    (zero : value w = 0) :
    (scan ((w, x) :: rows) t).1 = (scan rows t).1 ∧
    (scan ((w, x) :: rows) t).2 =
      max t.length w.length + t.length + (scan rows (subtract t w false).1).2 := by
  have h : ¬value t < value w := by omega
  rw [scan_miss w x rows t h]
  refine ⟨?_, rfl⟩
  change (scan rows (subtract t w false).1).1 = (scan rows t).1
  rw [scan_eq_ticketAt, scan_eq_ticketAt, subtract_value t w (by omega), zero, Nat.sub_zero]

/-! ## The table of a finite rational law -/

/-- Canonical binary words of a numerical ticket table. A zero weight is the empty word. -/
def encode (xs : List (ℕ × σ)) : List (List Bool × σ) :=
  xs.map fun r => (Nat.bits r.1, r.2)

theorem decode_encode (xs : List (ℕ × σ)) : decode (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    obtain ⟨n, x⟩ := r
    change (value (Nat.bits n), x) :: decode (encode xs) = (n, x) :: xs
    rw [ih, value_bits]

theorem encode_length (xs : List (ℕ × σ)) : (encode xs).length = xs.length := by
  simp [encode]

theorem weight_le_total (xs : List (ℕ × σ)) (r : ℕ × σ) (hr : r ∈ xs) :
    r.1 ≤ (xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp at hr
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hr with rfl | h
    · omega
    · have := ih h
      omega

theorem ticketDen_lt_block (l : Law σ) : ticketDen l < 2 ^ (Nat.log2 (ticketDen l) + 1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) _

/-- Mass bound: every weight of `ticketTable l` is at most the total `ticketDen l`, so its
canonical word fits in one fair-bit block. -/
theorem ticketTable_word_width (l : Law σ) :
    ∀ r ∈ encode (ticketTable l), r.1.length ≤ Nat.log2 (ticketDen l) + 1 := by
  intro r hr
  simp only [encode, List.mem_map] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  have mass := weight_le_total (ticketTable l) a ha
  rw [ticketTable_total] at mass
  exact bits_length_le (lt_of_le_of_lt mass (ticketDen_lt_block l))

/-- The scan of the actual table on a ticket word of one fair-bit block. The word may be any
block, in range or not. Rows of weight zero are included. -/
theorem ticketTable_scan (l : Law σ) (t : List Bool)
    (block : t.length = Nat.log2 (ticketDen l) + 1) :
    (scan (encode (ticketTable l)) t).1 = sampleBlock l (value t) ∧
    (scan (encode (ticketTable l)) t).2 ≤
      (countedTicketAt (ticketTable l) (value t)).2 * (2 * (Nat.log2 (ticketDen l) + 1)) ∧
    (scan (encode (ticketTable l)) t).2 ≤
      l.atoms.length * (2 * (Nat.log2 (ticketDen l) + 1)) := by
  have charge := scan_word_charge (encode (ticketTable l)) t (Nat.log2 (ticketDen l) + 1)
    (ticketTable_word_width l)
  rw [decode_encode, block, max_self] at charge
  have visits := scan_visits_le (encode (ticketTable l)) t
  rw [decode_encode, encode_length] at visits
  have rows : (ticketTable l).length = l.atoms.length := by simp [ticketTable]
  have answer := scan_eq_ticketAt (encode (ticketTable l)) t
  rw [decode_encode] at answer
  refine ⟨answer, ?_, ?_⟩
  · rw [Nat.two_mul]
    exact charge
  · rw [Nat.two_mul]
    exact charge.trans (Nat.mul_le_mul_right _ (visits.trans (le_of_eq rows)))

/-- An out-of-range ticket is rejected, after the scan has passed every row. -/
theorem ticketTable_scan_out_of_range (l : Law σ) (t : List Bool)
    (out : ticketDen l ≤ value t) : (scan (encode (ticketTable l)) t).1 = none := by
  rw [scan_eq_ticketAt, decode_encode, ticketAt_none, ticketTable_total]
  exact out

theorem ticketTable_scan_in_range (l : Law σ) (t : List Bool)
    (inside : value t < ticketDen l) : ∃ x, (scan (encode (ticketTable l)) t).1 = some x := by
  rw [scan_eq_ticketAt, decode_encode]
  cases h : ticketAt (ticketTable l) (value t) with
  | some x => exact ⟨x, rfl⟩
  | none =>
    rw [ticketAt_none, ticketTable_total] at h
    omega

/-- Polynomial bound for a table with at most `S` rows and denominators at most `2 ^ B`. -/
theorem ticketTable_scan_poly (l : Law σ) (S B : ℕ) (rows : l.atoms.length ≤ S)
    (den : ∀ a ∈ l.atoms, a.1.den ≤ 2 ^ B) (t : List Bool)
    (block : t.length = Nat.log2 (ticketDen l) + 1) :
    (scan (encode (ticketTable l)) t).1 = sampleBlock l (value t) ∧
    (scan (encode (ticketTable l)) t).2 ≤ S * (2 * (S * B + 1)) := by
  obtain ⟨answer, -, work⟩ := ticketTable_scan l t block
  exact ⟨answer, work.trans (Nat.mul_le_mul rows
    (Nat.mul_le_mul_left 2 (conditional_block_width l S B rows den)))⟩

/-! ## The fair-bit block -/

/-- The block `row i, …, row (i + n - 1)` as a little-endian word. `fairWord` reads the most
significant bit first, so the first bit read is the last bit of the word. -/
def tapeWord (row : ℕ → Bool) : ℕ → ℕ → List Bool
  | _, 0 => []
  | i, n + 1 => tapeWord row (i + 1) n ++ [row i]

theorem tapeWord_length (row : ℕ → Bool) (i n : ℕ) : (tapeWord row i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [tapeWord, ih]

/-- The number that `fairWord` reads from the tape is the value of the block word. -/
theorem fairWord_tape (row : ℕ → Bool) (i n : ℕ) :
    ((fairWord (tapeBitAt row) n).run i).1 = value (tapeWord row i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have step : ((fairWord (tapeBitAt row) (n + 1)).run i).1 =
        if row i then 2 ^ n + ((fairWord (tapeBitAt row) n).run (i + 1)).1
        else ((fairWord (tapeBitAt row) n).run (i + 1)).1 := rfl
    rw [step, ih, tapeWord, value_append, tapeWord_length]
    cases row i
    · simp [value]
    · simp [value]
      omega

/-- One metered physical step. Its output is the bit-level scan of the block read from the
tape, and the scan evaluates at most `2 * rows * block width` cells. -/
theorem meteredBlock_scan {τ : Type} (tape : ℕ → ℕ → Bool) (fallback : τ) (l : Law τ) (j : ℕ) :
    ((meteredBlock tape fallback l).run j).1 =
      ((scan (encode (ticketTable l))
        (tapeWord (tape j) 0 (Nat.log2 (ticketDen l) + 1))).1).getD fallback ∧
    (scan (encode (ticketTable l)) (tapeWord (tape j) 0 (Nat.log2 (ticketDen l) + 1))).2 ≤
      l.atoms.length * (2 * (Nat.log2 (ticketDen l) + 1)) := by
  obtain ⟨answer, -, work⟩ := ticketTable_scan l
    (tapeWord (tape j) 0 (Nat.log2 (ticketDen l) + 1)) (tapeWord_length _ _ _)
  refine ⟨?_, work⟩
  have drawn : ((meteredBlock tape fallback l).run j).1 =
      (sampleBlock l
        ((fairWord (tapeBitAt (tape j)) (Nat.log2 (ticketDen l) + 1)).run 0).1).getD fallback := rfl
  rw [drawn, fairWord_tape, answer]

#print axioms scan_eq_ticketAt
#print axioms scan_eq_countedTicketAt
#print axioms scan_word_charge
#print axioms scan_bit_bound
#print axioms scan_bit_linear
#print axioms scan_zero_weight
#print axioms ticketTable_scan
#print axioms ticketTable_scan_out_of_range
#print axioms ticketTable_scan_in_range
#print axioms ticketTable_scan_poly
#print axioms fairWord_tape
#print axioms meteredBlock_scan
end TicketBits
end KMeansHistory

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped Classical
noncomputable section

/-- Bit operations of the scan in one physical round. `B` is any bound on the widths of the
denominators of the round's transition weights. -/
theorem orderedRound_bit_scan [LinearOrder F] [Fintype F] (s : State F X Δ) (geom : Geometry F)
    (clock : Clock Δ) (threshold : State F X Δ → Graph F Δ → ℚ) (B : ℕ)
    (den : ∀ a ∈ (orderedRound s geom clock threshold).atoms, a.1.den ≤ 2 ^ B) (t : List Bool)
    (block : t.length = Nat.log2 (ticketDen (orderedRound s geom clock threshold)) + 1) :
    (TicketBits.scan (TicketBits.encode (ticketTable (orderedRound s geom clock threshold))) t).1 =
      sampleBlock (orderedRound s geom clock threshold) (TicketBits.value t) ∧
    (TicketBits.scan (TicketBits.encode (ticketTable (orderedRound s geom clock threshold))) t).2 ≤
      8 * (Fintype.card F * Δ + 1) ^ 12 * (2 * (8 * (Fintype.card F * Δ + 1) ^ 12 * B + 1)) :=
  TicketBits.ticketTable_scan_poly _ _ B (orderedRound_rows s geom clock threshold) den t block

#print axioms orderedRound_bit_scan
end
end KMeansPhysicalCopies
