import OpenAISupportQuery

/-!
# From the encoded metric and a facility restriction to the boxed assignment-LP query

Toolchain-neutral source. It imports only `OpenAISupportQuery`. The import closure of that module
is staged for OpenAI's pinned Lean 4.34.1 (`openai-reuse/upstream-objects`). It is also compiled
with the project's Lean 4.20.1. This file is checked on both toolchains.

* `Table` has the fields of `KMeansHistory.Decoded`. `Table.encode` writes the word format of
  `KMeansHistory.MetricInput.encode`: framed `n` and `k`, the client and facility masks, then the
  signed rational distances row by row. `decodeTable` copies `KMeansHistory.decodeTable`, and
  `decodeTable_encode` is its round trip on square tables.
* `rowList`, `colList`, `supportMatrix`, `supportRhs` and `queryMatrix` copy the slack-form joint
  optimality system of `KMeansLP.ClaudeAssignmentQuery`, with the metric data as explicit
  arguments. `assignmentQuestion` is the boxed full-support query built by
  `KMeansLP.ClaudeAssignmentQuery.assignmentBox`. `Table.question T F N` instantiates it with the
  scale `T.commonDen^2` and the coefficient cap `2^(4N+1)`.
* `queryRows` is the coefficient-row constructor. It lists the integer rows of that query in
  order, built from the sorted clients and facilities of the restriction.
-/

namespace KMeansLP.QueryInput
open Computability KMeansBoxQuery
open scoped BigOperators

/-! ## The encoded metric -/

/-- Prefix-free frame, as `KMeansHistory.frame`. -/
def frame : List Bool → List Bool
  | [] => [false]
  | b::bs => true::b::frame bs

def unframe : List Bool → Option (List Bool × List Bool)
  | false::rest => some ([],rest)
  | true::b::bs => (unframe bs).map fun p => (b::p.1,p.2)
  | _ => none

theorem unframe_frame (v rem : List Bool) : unframe (frame v ++ rem) = some (v,rem) := by
  induction v with
  | nil => simp [frame,unframe]
  | cons b bs ih =>
    simpa [frame,unframe] using
      congrArg (Option.map (fun p : List Bool × List Bool => (b::p.1,p.2))) ih

/-- Membership bits of a set of sites, as `KMeansHistory.mask`. -/
def mask {n : ℕ} (S : Finset (Fin n)) : List Bool := List.ofFn fun i : Fin n => decide (i ∈ S)

def readMask (n : ℕ) (bits : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => bits[i.val]?.getD false

theorem readMask_mask {n : ℕ} (S : Finset (Fin n)) : readMask n (mask S) = S := by
  ext j
  simp [mask,readMask]

theorem mask_length {n : ℕ} (S : Finset (Fin n)) : (mask S).length = n := by
  simp [mask]

/-- Sign, framed numerator magnitude and framed denominator, as `KMeansHistory.ratWord`. -/
def ratWord (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (frame (encodeNat q.num.natAbs) ++ frame (encodeNat q.den))

def rowEncoding (xs : List ℚ) : List Bool := (xs.map ratWord).flatten

/-- The decoded fields of an input word, as `KMeansHistory.Decoded`. -/
structure Table where
  n : ℕ
  k : ℕ
  clients : Finset (Fin n)
  facilities : Finset (Fin n)
  matrix : List (List ℚ)

/-- The input word of `KMeansHistory.MetricInput.encode`, written from the table. -/
def Table.encode (T : Table) : List Bool :=
  frame (encodeNat T.n) ++ frame (encodeNat T.k) ++ mask T.clients ++ mask T.facilities ++
    (T.matrix.map rowEncoding).flatten

/-- Distances read from the table, as `KMeansHistory.Decoded.distance`. -/
def Table.distance (T : Table) (i j : Fin T.n) : ℚ :=
  (T.matrix[i.val]?.getD [])[j.val]?.getD 0

/-- Product of the denominators of all distance cells, as `MetricInput.commonDen`. -/
def Table.commonDen (T : Table) : ℕ := (T.matrix.flatten.map Rat.den).prod

/-- `n` rows, each with `n` entries. -/
def Table.Square (T : Table) : Prop := T.matrix.length = T.n ∧ ∀ r ∈ T.matrix, r.length = T.n

def readNatural (bits : List Bool) : Option (ℕ × List Bool) :=
  (unframe bits).map fun p => (decodeNat p.1,p.2)

theorem readNatural_frame (n : ℕ) (rest : List Bool) :
    readNatural (frame (encodeNat n)++rest) = some (n,rest) := by
  simp [readNatural,unframe_frame]

def signedMagnitude (neg : Bool) (n : ℕ) : ℤ := if neg then -(n:ℤ) else n

theorem signedMagnitude_self (z : ℤ) : signedMagnitude (decide (z<0)) z.natAbs = z := by
  by_cases h : z<0
  · simp [signedMagnitude,h,abs_of_neg h]
  · simp [signedMagnitude,h,abs_of_nonneg (le_of_not_gt h)]

def readRational : List Bool → Option (ℚ × List Bool)
  | [] => none
  | neg::bits => do
    let (a,t) ← readNatural bits
    let (b,rest) ← readNatural t
    if b=0 then none else some (Rat.divInt (signedMagnitude neg a) b,rest)

theorem readRational_word (q : ℚ) (rest : List Bool) :
    readRational (ratWord q++rest) = some (q,rest) := by
  dsimp only [ratWord,List.cons_append,readRational]
  rw [List.append_assoc,readNatural_frame]
  dsimp only [Bind.bind,Option.bind]
  rw [readNatural_frame]
  change (if q.den=0 then none else
    some (Rat.divInt (signedMagnitude (decide (q.num<0)) q.num.natAbs) q.den,rest)) = _
  split
  · exact absurd ‹q.den = 0› q.den_ne_zero
  · rw [signedMagnitude_self,Rat.num_divInt_den]

def readMany {A : Type*} (get : List Bool → Option (A × List Bool)) :
    ℕ → List Bool → Option (List A × List Bool)
  | 0,bits => some ([],bits)
  | n+1,bits => do
    let (a,t) ← get bits
    let (xs,rest) ← readMany get n t
    pure (a::xs,rest)

theorem readMany_words {A : Type*} (get : List Bool → Option (A × List Bool))
    (encode : A → List Bool) (ok : ∀ a rest, get (encode a++rest) = some (a,rest))
    (xs : List A) (rest : List Bool) :
    readMany get xs.length ((xs.map encode).flatten++rest) = some (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [readMany,List.append_assoc,ok,ih]

theorem table_read (rows : List (List ℚ)) (n : ℕ) (width : ∀ row ∈ rows, row.length = n)
    (tail : List Bool) :
    readMany (readMany readRational n) rows.length ((rows.map rowEncoding).flatten++tail) =
      some (rows,tail) := by
  induction rows with
  | nil => rfl
  | cons x rows ih =>
    have w := width x (by simp)
    have one (bits) := readMany_words readRational ratWord readRational_word x bits
    rw [w] at one
    have later := ih (fun row mem => width row (List.mem_cons_of_mem _ mem))
    simp only [List.length_cons,List.map_cons,List.flatten_cons,List.append_assoc,readMany,
      rowEncoding]
    rw [one]
    change (readMany (readMany readRational n) rows.length
      ((rows.map rowEncoding).flatten++tail)).bind (fun p => some (x::p.1,p.2)) = _
    rw [later]
    rfl

/-- Copy of `KMeansHistory.decodeTable`. The declared dimension is checked before rows are read. -/
def decodeTable (bits : List Bool) : Option Table := do
  let (n,s) ← readNatural bits
  let (k,t) ← readNatural s
  if 2*n>t.length then none else
    let C := readMask n (t.take n)
    let u := t.drop n
    let F := readMask n (u.take n)
    let (rows,left) ← readMany (readMany readRational n) n (u.drop n)
    if left.isEmpty then some ⟨n,k,C,F,rows⟩ else none

theorem decodeTable_encode (T : Table) (sq : T.Square) : decodeTable T.encode = some T := by
  obtain ⟨n,k,C,F,M⟩ := T
  obtain ⟨rows,width⟩ := sq
  dsimp only at rows width
  subst rows
  let body := (M.map rowEncoding).flatten
  have read := table_read M M.length width []
  simp only [List.append_nil] at read
  have enough : ¬2*M.length>(mask C++(mask F++body)).length := by
    simp only [List.length_append,mask_length]; omega
  have splitMask (S : Finset (Fin M.length)) (rest : List Bool) :
      (mask S++rest).take M.length = mask S ∧ (mask S++rest).drop M.length = rest := by
    have t := List.take_left (l₁:=mask S) (l₂:=rest)
    have e := List.drop_left (l₁:=mask S) (l₂:=rest)
    rw [mask_length S] at t e
    exact ⟨t,e⟩
  simp only [Table.encode,List.append_assoc,decodeTable,readNatural_frame,Bind.bind,Option.bind]
  change (if 2*M.length>(mask C++(mask F++body)).length then none else _) = _
  split
  · exact absurd ‹_› enough
  rw [(splitMask C _).1,(splitMask C _).2,(splitMask F _).1,(splitMask F _).2]
  simp only [readMask_mask]
  change (readMany (readMany readRational M.length) M.length body).bind _ = _
  rw [read]
  rfl

/-! ## The restricted squared assignment LP in slack form

Copies of `KMeansLP.ascending`, `KMeansLP.columns`, `KMeansLP.constraintRows` and of the
definitions in `KMeansLP.ClaudeAssignmentQuery`, with explicit metric data. -/

def ascending {n : ℕ} (S : Finset (Fin n)) : List S := S.attach.sort (· ≤ ·)

def columns {n : ℕ} (C F : Finset (Fin n)) : List (Col C F) :=
  ((ascending C).product (ascending F)).map Sum.inl ++ (ascending F).map Sum.inr

def constraintRows {n : ℕ} (C F : Finset (Fin n)) : List (Row C F) :=
  let J := ascending C
  let G := ascending F
  let pairs := J.product G
  J.map service ++ pairs.map (fun p => link p.1 p.2) ++ [budget] ++ G.map upper ++
    pairs.map (fun p => xLower p.1 p.2) ++ G.map yLower

/-- Rows of `jointRows`: primal rows, both halves of dual feasibility, dual nonnegativity,
and the reversed duality-gap row. -/
abbrev JointRow (J F : Type*) := Row J F ⊕ (Col J F ⊕ (Col J F ⊕ (Row J F ⊕ Unit)))

/-- Columns of the slack form: primal variables, dual variables, one slack per joint row. -/
abbrev SlackCol (J F : Type*) := (Col J F ⊕ Row J F) ⊕ JointRow J F

/-! Decidable equality on these index types, assembled from the factors, as in
`ClaudeAssignmentQuery`. They are stated for `Type`, which covers the restriction subtypes.
Lean 4.34.1 needs a larger `synthInstance.maxSize` to assemble them. -/
set_option synthInstance.maxSize 1024

local instance rowDecEq {J F : Type} [DecidableEq J] [DecidableEq F] : DecidableEq (Row J F) :=
  inferInstance
local instance colDecEq {J F : Type} [DecidableEq J] [DecidableEq F] : DecidableEq (Col J F) :=
  inferInstance
local instance jointRowDecEq {J F : Type} [DecidableEq J] [DecidableEq F] :
    DecidableEq (JointRow J F) := inferInstance
local instance slackColDecEq {J F : Type} [DecidableEq J] [DecidableEq F] :
    DecidableEq (SlackCol J F) := inferInstance

/-- All joint rows, in the order of `constraintRows` and `columns`. -/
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

/-- Coefficients of the slack form of the joint optimality system of the restricted squared
assignment LP `A`, `rhs k`, `obj d`. -/
def supportMatrix {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n)) (k : ℕ) :
    JointRow C F → SlackCol C F → ℚ
  | r, .inl v => jointRows (A (J:=C) (I:=F)) (rhs k) (obj (fun (j : C) (i : F) => d j.val i.val)) r v
  | r, .inr s => if r = s then 1 else 0

/-- Right-hand side of the same system. -/
def supportRhs {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n)) (k : ℕ)
    (r : JointRow C F) : ℚ :=
  jointRhs (rhs k) (obj (fun (j : C) (i : F) => d j.val i.val)) r

/-- The rational matrix of the support search, with columns indexed by `Fin`. -/
def queryMatrix {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n)) (k : ℕ)
    (r : JointRow C F) (j : Fin (colList C F).length) : ℚ :=
  supportMatrix d C F k r ((colList C F).get j)

/-- The boxed query of the full support, as in `ClaudeAssignmentQuery.assignmentBox`. -/
def assignmentQuestion {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n)) (k Q K : ℕ) :
    Question :=
  scaledSupportQuestion (rowList C F) (queryMatrix d C F k) (supportRhs d C F k) Q K Finset.univ

/-- The query of the table for the facility restriction `F`, with coefficient cap `2^(4N+1)`.
Every use takes `N` to be the length of the metric word `T.encode`, as `assignmentBox` does. -/
def Table.question (T : Table) (F : Finset (Fin T.n)) (N : ℕ) : Question :=
  assignmentQuestion T.distance T.clients F T.k (T.commonDen^2) (2^(4*N+1))

/-! ## The coefficient-row constructor -/

/-- `scaledEntry Q` of each coefficient of one joint row, in the column order of `colList`. This
is the numerator of `Q·u`, which equals `Q·u` whenever `Q·u` is an integer. For a metric input and
`Q = commonDen^2` every entry is such an integer (`ClaudeAssignmentQuery.query_inputs`). -/
def intRow {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n)) (k Q : ℕ)
    (r : JointRow C F) : List ℤ :=
  (colList C F).map fun c => scaledEntry Q (supportMatrix d C F k r c)

/-- `scaledEntry Q` of the right-hand side of one joint row. -/
def intRhs {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n)) (k Q : ℕ)
    (r : JointRow C F) : ℤ :=
  scaledEntry Q (supportRhs d C F k r)

/-- The integer rows of the boxed full-support query, in three blocks: every joint row in
`rowList` order as an upper bound, then every joint row negated, then one nonnegativity row per
column. -/
def queryRows {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n)) (k Q : ℕ) :
    List (List ℤ × ℤ) :=
  (rowList C F).map (fun r => (intRow d C F k Q r, intRhs d C F k Q r)) ++
  (rowList C F).map (fun r => ((intRow d C F k Q r).map (fun z => -z), -intRhs d C F k Q r)) ++
  (List.finRange (colList C F).length).map (fun j =>
    ((List.finRange (colList C F).length).map (fun t => if t = j then (-1 : ℤ) else 0), 0))

/-- The integer rows of the query of a table. -/
def Table.rows (T : Table) (F : Finset (Fin T.n)) : List (List ℤ × ℤ) :=
  queryRows T.distance T.clients F T.k (T.commonDen^2)

#print axioms decodeTable_encode
end KMeansLP.QueryInput
