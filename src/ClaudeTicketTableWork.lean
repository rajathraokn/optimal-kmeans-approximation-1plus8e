import ClaudeTicketBitWork

/-!
# Bit operations for constructing the ticket table

`ClaudeTicketBitWork` counts the bit operations of scanning a ticket table that is already
written in binary. This file counts the bit operations of writing that table, starting from the
binary numerators and denominators of the weights of a finite rational law.

`ticketTable l` gives the atom with weight `q` the count `q.num.natAbs * (D / q.den)`, where
`D = ticketDen l` is the product of all denominators. The construction below computes exactly
this, with three more bit-serial routines on little-endian words.

* `addInto acc x` is a ripple-carry adder on the register `acc`: one `addCell` for every bit of
  the register.
* `multiply a b` is shift-and-add multiplication: one pass of `addInto` over the accumulator
  for every bit of `b`. The result register has `a.length + b.length` bits.
* `divMod d n` is restoring division: for every bit of the dividend `n`, one comparison
  (`lessThan`) and at most one subtraction (`subtract`) on a register of `d.length + 1` bits.

`buildTable` multiplies the denominators together (`product`) and then, for every atom, divides
the product by the atom's denominator and multiplies the quotient by its numerator.

As in `ClaudeTicketBitWork`, the second component of every routine is the number of cell
evaluations (`ltCell`, `subCell`, `addCell`), and nothing else is charged. Selecting the addend
by a multiplier bit, shifting a register by one position and dropping a top bit that is known
to be zero are wiring and are not counted. This is a count of bit operations of these routines.
It is not a statement about a Turing machine.
-/

namespace KMeansHistory
namespace TicketBits

variable {σ : Type*}

/-! ## More facts about words -/

theorem value_replicate_false (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, value, ih]
    simp

/-- Dropping high bits does not change a value that fits in the remaining width. -/
theorem value_take {w : List Bool} {k : ℕ} (h : value w < 2 ^ k) :
    value (w.take k) = value w := by
  induction w generalizing k with
  | nil => simp
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [value, pow_zero] at h
      simp only [List.take_zero, value]
      omega
    | succ k =>
      have small : value bs < 2 ^ k := by
        rw [value, pow_succ] at h
        split at h <;> omega
      rw [List.take_succ_cons, value, value, ih small]

theorem value_select (b : Bool) (a : List Bool) :
    value (if b then a else []) = (if b then 1 else 0) * value a := by
  cases b <;> simp [value]

theorem sum_le_length_mul (xs : List ℕ) (M : ℕ) (cap : ∀ x ∈ xs, x ≤ M) :
    xs.sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head : x ≤ M := cap x (List.mem_cons_self ..)
    have tail := ih (fun y hy => cap y (List.mem_cons_of_mem _ hy))
    rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ## The adder -/

/-- One full-adder cell: the sum bit and the outgoing carry. -/
def addCell (a b carry : Bool) : Bool × Bool :=
  ((a != b) != carry, (a && b) || (a && carry) || (b && carry))

/-- Ripple-carry addition into the register of the first word. The result has the width of
the first word, and the second component counts the adder cells that were evaluated. -/
def addInto : List Bool → List Bool → Bool → List Bool × ℕ
  | [], _, _ => ([], 0)
  | a :: as, bs, carry =>
    let cell := addCell a (bs.headD false) carry
    let rest := addInto as bs.tail cell.2
    (cell.1 :: rest.1, rest.2 + 1)

/-- The adder is exact whenever the sum fits in the register. -/
theorem addInto_spec (as bs : List Bool) (carry : Bool)
    (fits : value as + value bs + (if carry then 1 else 0) < 2 ^ as.length) :
    value (addInto as bs carry).1 = value as + value bs + (if carry then 1 else 0) := by
  induction as generalizing bs carry with
  | nil =>
    simp only [value, List.length_nil, pow_zero] at fits
    simp only [addInto, value]
    omega
  | cons a as ih =>
    rw [List.length_cons, pow_succ] at fits
    cases bs with
    | nil =>
      have step := ih [] (addCell a false carry).2
      cases a <;> cases carry <;> simp [addCell, addInto, value] at fits step ⊢ <;> omega
    | cons b bs =>
      have step := ih bs (addCell a b carry).2
      cases a <;> cases b <;> cases carry <;>
        simp [addCell, addInto, value] at fits step ⊢ <;> omega

theorem addInto_length (as bs : List Bool) (carry : Bool) :
    (addInto as bs carry).1.length = as.length := by
  induction as generalizing bs carry with
  | nil => rfl
  | cons a as ih => simp only [addInto, List.length_cons, ih]

theorem addInto_cost (as bs : List Bool) (carry : Bool) :
    (addInto as bs carry).2 = as.length := by
  induction as generalizing bs carry with
  | nil => rfl
  | cons a as ih => simp only [addInto, ih, List.length_cons]

/-! ## Multiplication -/

/-- Shift-and-add multiplication. For every bit of the second word, the accumulator is shifted
by one position and the first word is added if the bit is set. -/
def multiply (a : List Bool) : List Bool → List Bool × ℕ
  | [] => (List.replicate a.length false, 0)
  | b :: bs =>
    let rest := multiply a bs
    let sum := addInto (false :: rest.1) (if b then a else []) false
    (sum.1, rest.2 + sum.2)

theorem multiply_length (a b : List Bool) : (multiply a b).1.length = a.length + b.length := by
  induction b with
  | nil => simp [multiply]
  | cons b bs ih =>
    simp only [multiply, addInto_length, List.length_cons]
    omega

theorem multiply_value (a b : List Bool) : value (multiply a b).1 = value a * value b := by
  induction b with
  | nil => simp [multiply, value, value_replicate_false]
  | cons b bs ih =>
    have prod : value a * value (b :: bs) < 2 ^ a.length * 2 ^ (b :: bs).length :=
      Nat.mul_lt_mul'' (value_lt a) (value_lt (b :: bs))
    rw [← pow_add, value, List.length_cons, ← Nat.add_assoc] at prod
    have fits : value (false :: (multiply a bs).1) + value (if b then a else []) +
        (if false then 1 else 0) < 2 ^ (false :: (multiply a bs).1).length := by
      rw [List.length_cons, multiply_length, value_select, value, ih]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [prod]
    simp only [multiply]
    rw [addInto_spec _ _ _ fits, value_select, value, value, ih]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring

theorem multiply_cost (a b : List Bool) :
    (multiply a b).2 ≤ b.length * (a.length + b.length) := by
  induction b with
  | nil => simp [multiply]
  | cons b bs ih =>
    have len := multiply_length a bs
    have expand : (bs.length + 1) * (a.length + (bs.length + 1)) =
        bs.length * (a.length + bs.length) + (a.length + bs.length + 1) + bs.length := by ring
    simp only [multiply, addInto_cost, List.length_cons, len]
    omega

/-! ## Division -/

/-- Restoring division. The dividend is read from its most significant bit. Each step shifts
the next bit into the remainder, compares the remainder with the divisor, and subtracts the
divisor if it fits. The result is the quotient with the width of the dividend and the remainder
with the width of the divisor. -/
def divMod (d : List Bool) : List Bool → (List Bool × List Bool) × ℕ
  | [] => (([], List.replicate d.length false), 0)
  | n0 :: ns =>
    let rest := divMod d ns
    let r := n0 :: rest.1.2
    let test := lessThan r d false
    if test.1 then ((false :: rest.1.1, r.take d.length), rest.2 + test.2)
    else
      let diff := subtract r d false
      ((true :: rest.1.1, diff.1.take d.length), rest.2 + test.2 + diff.2)

theorem divMod_spec (d : List Bool) (dpos : 0 < value d) (n : List Bool) :
    value (divMod d n).1.1 * value d + value (divMod d n).1.2 = value n ∧
    value (divMod d n).1.2 < value d ∧
    (divMod d n).1.2.length = d.length ∧
    (divMod d n).1.1.length = n.length ∧
    (divMod d n).2 ≤ n.length * (2 * (d.length + 1)) := by
  induction n with
  | nil =>
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · simp [divMod, value, value_replicate_false]
    · simpa [divMod, value_replicate_false] using dpos
    · simp [divMod]
    · simp [divMod]
  | cons n0 ns ih =>
    obtain ⟨euclid, small, rlen, qlen, work⟩ := ih
    generalize hrest : divMod d ns = rest at euclid small rlen qlen work
    obtain ⟨⟨q, r⟩, c⟩ := rest
    simp only at euclid small rlen qlen work
    have dlt := value_lt d
    have cmp : (lessThan (n0 :: r) d false).2 = d.length + 1 := by
      rw [lessThan_cost, List.length_cons, rlen]
      omega
    have two : value (n0 :: r) < 2 * value d := by
      rw [value]
      split <;> omega
    by_cases h : value (n0 :: r) < value d
    · have test := (lessThan_iff (n0 :: r) d).mpr h
      have keep : value ((n0 :: r).take d.length) = value (n0 :: r) :=
        value_take (lt_trans h dlt)
      have e : divMod d (n0 :: ns) =
          ((false :: q, (n0 :: r).take d.length), c + (d.length + 1)) := by
        simp only [divMod, hrest, test, cmp, ↓reduceIte]
      rw [e]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change value (false :: q) * value d + value ((n0 :: r).take d.length) = value (n0 :: ns)
        rw [keep, value, value, value]
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [euclid]
      · change value ((n0 :: r).take d.length) < value d
        rw [keep]
        exact h
      · change ((n0 :: r).take d.length).length = d.length
        rw [List.length_take, List.length_cons, rlen]
        omega
      · change (false :: q).length = (n0 :: ns).length
        rw [List.length_cons, List.length_cons, qlen]
      · change c + (d.length + 1) ≤ (n0 :: ns).length * (2 * (d.length + 1))
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    · have test : (lessThan (n0 :: r) d false).1 = false := by
        simpa using (not_congr (lessThan_iff (n0 :: r) d)).mpr h
      have sub := subtract_value (n0 :: r) d (by omega)
      have back : value (subtract (n0 :: r) d false).1 + value d = value (n0 :: r) := by omega
      have keep : value ((subtract (n0 :: r) d false).1.take d.length) =
          value (subtract (n0 :: r) d false).1 := value_take (by omega)
      have scost : (subtract (n0 :: r) d false).2 = d.length + 1 := by
        rw [subtract_cost, List.length_cons, rlen]
      have e : divMod d (n0 :: ns) =
          ((true :: q, (subtract (n0 :: r) d false).1.take d.length),
            c + (d.length + 1) + (d.length + 1)) := by
        simp only [divMod, hrest, test, cmp, scost, Bool.false_eq_true, ↓reduceIte]
      rw [e]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change value (true :: q) * value d +
          value ((subtract (n0 :: r) d false).1.take d.length) = value (n0 :: ns)
        rw [keep, value, value]
        rw [value] at back
        simp only [↓reduceIte]
        linarith [euclid, back]
      · change value ((subtract (n0 :: r) d false).1.take d.length) < value d
        rw [keep]
        omega
      · change ((subtract (n0 :: r) d false).1.take d.length).length = d.length
        rw [List.length_take, subtract_length, List.length_cons, rlen]
        omega
      · change (true :: q).length = (n0 :: ns).length
        rw [List.length_cons, List.length_cons, qlen]
      · change c + (d.length + 1) + (d.length + 1) ≤ (n0 :: ns).length * (2 * (d.length + 1))
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-! ## The common denominator -/

/-- The product of a list of words, by repeated multiplication. -/
def product : List (List Bool) → List Bool × ℕ
  | [] => ([true], 0)
  | d :: ds =>
    let rest := product ds
    let p := multiply rest.1 d
    (p.1, rest.2 + p.2)

theorem product_value (ds : List (List Bool)) : value (product ds).1 = (ds.map value).prod := by
  induction ds with
  | nil => simp [product, value]
  | cons d ds ih =>
    simp only [product, multiply_value, ih, List.map_cons, List.prod_cons]
    exact Nat.mul_comm _ _

theorem product_length (ds : List (List Bool)) :
    (product ds).1.length = 1 + (ds.map List.length).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [product, multiply_length, ih, List.map_cons, List.sum_cons]
    omega

theorem product_width (ds : List (List Bool)) (B W : ℕ) (narrow : ∀ d ∈ ds, d.length ≤ B)
    (wide : 1 + ds.length * B ≤ W) : (product ds).1.length ≤ W := by
  have total := sum_le_length_mul (ds.map List.length) B (by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact narrow d hd)
  rw [List.length_map] at total
  rw [product_length]
  omega

theorem product_cost (ds : List (List Bool)) (B W : ℕ) (narrow : ∀ d ∈ ds, d.length ≤ B)
    (wide : 1 + ds.length * B ≤ W) : (product ds).2 ≤ ds.length * (B * (W + B)) := by
  induction ds with
  | nil => simp [product]
  | cons d ds ih =>
    have hd : d.length ≤ B := narrow d (List.mem_cons_self ..)
    have tailNarrow : ∀ e ∈ ds, e.length ≤ B := fun e he => narrow e (List.mem_cons_of_mem _ he)
    rw [List.length_cons, Nat.add_mul, Nat.one_mul] at wide
    have tailWide : 1 + ds.length * B ≤ W := by omega
    have rest := ih tailNarrow tailWide
    have restLen := product_width ds B W tailNarrow tailWide
    have step : (multiply (product ds).1 d).2 ≤ B * (W + B) :=
      (multiply_cost _ _).trans (Nat.mul_le_mul hd (Nat.add_le_add restLen hd))
    simp only [product, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ## The table -/

/-- One row of the table: the quotient of the common denominator by the row's denominator,
times the row's numerator. -/
def buildRow (D num den : List Bool) : List Bool × ℕ :=
  let q := divMod den D
  let c := multiply q.1.1 num
  (c.1, q.2 + c.2)

theorem buildRow_spec (D num den : List Bool) (dpos : 0 < value den) (B W : ℕ)
    (hn : num.length ≤ B) (hd : den.length ≤ B) (hD : D.length ≤ W) :
    value (buildRow D num den).1 = value num * (value D / value den) ∧
    (buildRow D num den).1.length ≤ W + B ∧
    (buildRow D num den).2 ≤ W * (2 * (B + 1)) + B * (W + B) := by
  obtain ⟨euclid, small, -, qlen, work⟩ := divMod_spec den dpos D
  have quot : value D / value den = value (divMod den D).1.1 :=
    ((Nat.div_mod_unique dpos).mpr ⟨by rw [← euclid]; ring, small⟩).1
  have mcost := multiply_cost (divMod den D).1.1 num
  rw [qlen] at mcost
  refine ⟨?_, ?_, ?_⟩
  · change value (multiply (divMod den D).1.1 num).1 = _
    rw [multiply_value, quot, Nat.mul_comm]
  · change (multiply (divMod den D).1.1 num).1.length ≤ _
    rw [multiply_length, qlen]
    omega
  · change (divMod den D).2 + (multiply (divMod den D).1.1 num).2 ≤ _
    have a : (divMod den D).2 ≤ W * (2 * (B + 1)) :=
      work.trans (Nat.mul_le_mul hD (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hd 1)))
    have b : (multiply (divMod den D).1.1 num).2 ≤ B * (W + B) :=
      mcost.trans (Nat.mul_le_mul hn (Nat.add_le_add hD hn))
    omega

/-- All rows, for the common denominator `D`. An atom is given by the words of its numerator
and of its denominator. -/
def buildRows (D : List Bool) :
    List ((List Bool × List Bool) × σ) → List (List Bool × σ) × ℕ
  | [] => ([], 0)
  | ((num, den), x) :: rest =>
    let row := buildRow D num den
    let tail := buildRows D rest
    ((row.1, x) :: tail.1, row.2 + tail.2)

theorem buildRows_spec (D : List Bool) (B W : ℕ) (hD : D.length ≤ W)
    (atoms : List ((List Bool × List Bool) × σ))
    (caps : ∀ a ∈ atoms, a.1.1.length ≤ B ∧ a.1.2.length ≤ B ∧ 0 < value a.1.2) :
    decode (buildRows D atoms).1 =
      atoms.map (fun a => (value a.1.1 * (value D / value a.1.2), a.2)) ∧
    (∀ r ∈ (buildRows D atoms).1, r.1.length ≤ W + B) ∧
    (buildRows D atoms).1.length = atoms.length ∧
    (buildRows D atoms).2 ≤ atoms.length * (W * (2 * (B + 1)) + B * (W + B)) := by
  induction atoms with
  | nil => exact ⟨rfl, (by intro r hr; cases hr), rfl, (by simp [buildRows])⟩
  | cons a atoms ih =>
    obtain ⟨⟨num, den⟩, x⟩ := a
    obtain ⟨hn, hd, dpos⟩ := caps ((num, den), x) (List.mem_cons_self ..)
    obtain ⟨vals, widths, len, cost⟩ := ih (fun a ha => caps a (List.mem_cons_of_mem _ ha))
    obtain ⟨v, w, c⟩ := buildRow_spec D num den dpos B W hn hd hD
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (value (buildRow D num den).1, x) :: decode (buildRows D atoms).1 =
        (value num * (value D / value den), x) :: List.map _ atoms
      rw [vals, v]
    · intro r hr
      change r ∈ ((buildRow D num den).1, x) :: (buildRows D atoms).1 at hr
      rcases List.mem_cons.mp hr with rfl | later
      · exact w
      · exact widths r later
    · change (buildRows D atoms).1.length + 1 = atoms.length + 1
      rw [len]
    · change (buildRow D num den).2 + (buildRows D atoms).2 ≤ (atoms.length + 1) * _
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- The whole construction: the common denominator, then one row for every atom. -/
def buildTable (atoms : List ((List Bool × List Bool) × σ)) : List (List Bool × σ) × ℕ :=
  let D := product (atoms.map fun a => a.1.2)
  let rows := buildRows D.1 atoms
  (rows.1, D.2 + rows.2)

theorem buildTable_spec (atoms : List ((List Bool × List Bool) × σ)) (B W : ℕ)
    (caps : ∀ a ∈ atoms, a.1.1.length ≤ B ∧ a.1.2.length ≤ B ∧ 0 < value a.1.2)
    (wide : 1 + atoms.length * B ≤ W) :
    decode (buildTable atoms).1 = atoms.map (fun a =>
      (value a.1.1 * ((atoms.map fun a => value a.1.2).prod / value a.1.2), a.2)) ∧
    (∀ r ∈ (buildTable atoms).1, r.1.length ≤ W + B) ∧
    (buildTable atoms).1.length = atoms.length ∧
    (buildTable atoms).2 ≤
      atoms.length * (B * (W + B)) + atoms.length * (W * (2 * (B + 1)) + B * (W + B)) := by
  have narrow : ∀ d ∈ atoms.map (fun a => a.1.2), d.length ≤ B := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    exact (caps a ha).2.1
  have wide' : 1 + (atoms.map fun a => a.1.2).length * B ≤ W := by
    rw [List.length_map]
    exact wide
  have pcost := product_cost _ B W narrow wide'
  have pwidth := product_width _ B W narrow wide'
  have pvalue := product_value (atoms.map fun a => a.1.2)
  rw [List.length_map] at pcost
  rw [List.map_map] at pvalue
  obtain ⟨vals, widths, len, cost⟩ :=
    buildRows_spec (product (atoms.map fun a => a.1.2)).1 B W pwidth atoms caps
  rw [pvalue] at vals
  refine ⟨vals, widths, len, ?_⟩
  change (product (atoms.map fun a => a.1.2)).2 +
    (buildRows (product (atoms.map fun a => a.1.2)).1 atoms).2 ≤ _
  omega

/-! ## The table of a finite rational law -/

/-- The binary input of the construction: the numerator and the denominator of every weight. -/
def encodeAtoms (l : Law σ) : List ((List Bool × List Bool) × σ) :=
  l.atoms.map fun a => ((Nat.bits a.1.num.natAbs, Nat.bits a.1.den), a.2)

/-- Cells charged for constructing the table of at most `S` atoms whose numerators and
denominators have at most `B` bits. -/
def buildBound (S B : ℕ) : ℕ :=
  S * (B * (1 + S * B + B)) + S * ((1 + S * B) * (2 * (B + 1)) + B * (1 + S * B + B))

theorem buildBound_le (S B : ℕ) : buildBound S B ≤ 4 * (S + 1) ^ 2 * (B + 1) ^ 2 := by
  simp only [buildBound]
  linarith [Nat.zero_le (S * B), Nat.zero_le (S * S), Nat.zero_le (B * B),
    Nat.zero_le (S * S * B), Nat.zero_le (S * B * B), Nat.zero_le (S * S * B * B)]

/-- The construction returns a table of binary words for exactly `ticketTable l`. Its rows
have at most `1 + S * B + B` bits and it evaluates at most `buildBound S B` cells. -/
theorem ticketTable_build (l : Law σ) (S B : ℕ) (rows : l.atoms.length ≤ S)
    (num : ∀ a ∈ l.atoms, a.1.num.natAbs < 2 ^ B) (den : ∀ a ∈ l.atoms, a.1.den < 2 ^ B) :
    decode (buildTable (encodeAtoms l)).1 = ticketTable l ∧
    (∀ r ∈ (buildTable (encodeAtoms l)).1, r.1.length ≤ 1 + S * B + B) ∧
    (buildTable (encodeAtoms l)).1.length = l.atoms.length ∧
    (buildTable (encodeAtoms l)).2 ≤ buildBound S B := by
  have caps : ∀ a ∈ encodeAtoms l, a.1.1.length ≤ B ∧ a.1.2.length ≤ B ∧ 0 < value a.1.2 := by
    intro a ha
    simp only [encodeAtoms, List.mem_map] at ha
    obtain ⟨q, hq, rfl⟩ := ha
    refine ⟨bits_length_le (num q hq), bits_length_le (den q hq), ?_⟩
    change 0 < value (Nat.bits q.1.den)
    rw [value_bits]
    exact q.1.den_pos
  have len : (encodeAtoms l).length = l.atoms.length := by simp [encodeAtoms]
  have wide : 1 + (encodeAtoms l).length * B ≤ 1 + S * B := by
    rw [len]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right B rows) 1
  have dens : ((encodeAtoms l).map fun a => value a.1.2).prod = ticketDen l := by
    unfold encodeAtoms ticketDen
    rw [List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply, value_bits]
  obtain ⟨vals, widths, rowsLen, cost⟩ := buildTable_spec (encodeAtoms l) B (1 + S * B) caps wide
  refine ⟨?_, widths, rowsLen.trans len, ?_⟩
  · rw [vals, dens]
    unfold encodeAtoms ticketTable
    rw [List.map_map]
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply, value_bits, ticketCount]
  · rw [len] at cost
    exact cost.trans (Nat.add_le_add (Nat.mul_le_mul_right _ rows) (Nat.mul_le_mul_right _ rows))

/-- Constructing the table and scanning it for one ticket word. -/
theorem ticketTable_build_and_scan (l : Law σ) (S B : ℕ) (rows : l.atoms.length ≤ S)
    (num : ∀ a ∈ l.atoms, a.1.num.natAbs < 2 ^ B) (den : ∀ a ∈ l.atoms, a.1.den < 2 ^ B)
    (t : List Bool) :
    (scan (buildTable (encodeAtoms l)).1 t).1 = sampleBlock l (value t) ∧
    (buildTable (encodeAtoms l)).2 + (scan (buildTable (encodeAtoms l)).1 t).2 ≤
      buildBound S B + S * (2 * t.length + (1 + S * B + B)) := by
  obtain ⟨vals, widths, len, cost⟩ := ticketTable_build l S B rows num den
  have answer := scan_eq_ticketAt (buildTable (encodeAtoms l)).1 t
  rw [vals] at answer
  have work := scan_bit_bound (buildTable (encodeAtoms l)).1 t (1 + S * B + B) widths
  rw [len] at work
  exact ⟨answer, Nat.add_le_add cost (work.trans (Nat.mul_le_mul_right _ rows))⟩

/-! ## Denominator bounds only -/

theorem law_weight_le_one (l : Law σ) (a : ℚ × σ) (ha : a ∈ l.atoms) : a.1 ≤ 1 := by
  have h := List.single_le_sum (l := l.atoms.map Prod.fst) (by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact l.nonneg b hb) a.1 (List.mem_map_of_mem ha)
  rw [l.total] at h
  exact h

/-- In a law every numerator is at most its denominator. -/
theorem law_num_le_den (l : Law σ) (a : ℚ × σ) (ha : a ∈ l.atoms) :
    a.1.num.natAbs ≤ a.1.den := by
  have nonneg : 0 ≤ a.1.num := Rat.num_nonneg.mpr (l.nonneg a ha)
  have le : (a.1.num : ℚ) / (a.1.den : ℚ) ≤ 1 := by
    rw [Rat.num_div_den]
    exact law_weight_le_one l a ha
  have cast : (a.1.num : ℚ) ≤ (a.1.den : ℚ) :=
    (div_le_one (by exact_mod_cast a.1.den_pos)).mp le
  have int : a.1.num ≤ (a.1.den : ℤ) := by exact_mod_cast cast
  omega

/-- Construction and one scan for a table with at most `S` rows and denominators at most
`2 ^ B`, on a ticket word of one fair-bit block. The bound is a polynomial in `S` and `B`. -/
theorem ticketTable_build_and_scan_block (l : Law σ) (S B : ℕ) (rows : l.atoms.length ≤ S)
    (den : ∀ a ∈ l.atoms, a.1.den ≤ 2 ^ B) (t : List Bool)
    (block : t.length = Nat.log2 (ticketDen l) + 1) :
    (scan (buildTable (encodeAtoms l)).1 t).1 = sampleBlock l (value t) ∧
    (buildTable (encodeAtoms l)).2 + (scan (buildTable (encodeAtoms l)).1 t).2 ≤
      buildBound S (B + 1) + S * (2 * (S * B + 1) + (1 + S * (B + 1) + (B + 1))) := by
  have grow : 2 ^ B < 2 ^ (B + 1) := by
    have p := Nat.two_pow_pos B
    rw [pow_succ]
    omega
  have den' : ∀ a ∈ l.atoms, a.1.den < 2 ^ (B + 1) := fun a ha => lt_of_le_of_lt (den a ha) grow
  have num' : ∀ a ∈ l.atoms, a.1.num.natAbs < 2 ^ (B + 1) :=
    fun a ha => lt_of_le_of_lt ((law_num_le_den l a ha).trans (den a ha)) grow
  obtain ⟨answer, work⟩ := ticketTable_build_and_scan l S (B + 1) rows num' den' t
  have width := conditional_block_width l S B rows den
  rw [← block] at width
  refine ⟨answer, work.trans (Nat.add_le_add_left (Nat.mul_le_mul_left S ?_) _)⟩
  omega

#print axioms addInto_spec
#print axioms multiply_value
#print axioms multiply_cost
#print axioms divMod_spec
#print axioms product_value
#print axioms product_cost
#print axioms buildTable_spec
#print axioms buildBound_le
#print axioms ticketTable_build
#print axioms ticketTable_build_and_scan
#print axioms law_num_le_den
#print axioms ticketTable_build_and_scan_block
end TicketBits
end KMeansHistory
