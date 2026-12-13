import MetricInput

namespace KMeansHistory
open Computability

def readNatural (bits : List Bool) : Option (ℕ × List Bool) :=
  (unframe bits).map fun p => (decodeNat p.1,p.2)

theorem readNatural_frame (n : ℕ) (rest : List Bool) :
    readNatural (frame (encodeNat n)++rest)=some (n,rest) := by
  simp [readNatural,unframe_frame]

def signedMagnitude (neg : Bool) (n : ℕ) : ℤ := if neg then -(n:ℤ) else n

theorem signedMagnitude_self (z : ℤ) : signedMagnitude (decide (z<0)) z.natAbs=z := by
  by_cases h : z<0
  · simp [signedMagnitude,h,Int.natCast_natAbs,abs_of_neg h]
  · simp [signedMagnitude,h,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]

def readRational : List Bool → Option (ℚ × List Bool)
  | [] => none
  | neg::bits => do
    let (a,t) ← readNatural bits
    let (b,rest) ← readNatural t
    if b=0 then none else some (Rat.divInt (signedMagnitude neg a) b,rest)

theorem readRational_word (q : ℚ) (rest : List Bool) :
    readRational (ratWord q++rest)=some (q,rest) := by
  dsimp only [ratWord,List.cons_append,readRational]
  rw [List.append_assoc,readNatural_frame]
  dsimp only [Bind.bind,Option.bind]
  rw [readNatural_frame]
  change (if q.den=0 then none else some (Rat.divInt (signedMagnitude (decide (q.num<0)) q.num.natAbs) q.den,rest))=_
  rw [if_neg q.den_ne_zero,signedMagnitude_self,Rat.num_divInt_den]

def readMany {A : Type*} (get : List Bool → Option (A × List Bool)) :
    ℕ → List Bool → Option (List A × List Bool)
  | 0,bits => some ([],bits)
  | n+1,bits => do
    let (a,t) ← get bits
    let (xs,rest) ← readMany get n t
    pure (a::xs,rest)

theorem readMany_words {A : Type*} (get : List Bool → Option (A × List Bool))
    (encode : A → List Bool) (ok : ∀ a rest,get (encode a++rest)=some (a,rest))
    (xs : List A) (rest : List Bool) :
    readMany get xs.length ((xs.map encode).flatten++rest)=some (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [readMany,List.append_assoc,ok,ih]

structure Decoded where
  n : ℕ
  k : ℕ
  clients : Finset (Fin n)
  facilities : Finset (Fin n)
  matrix : List (List ℚ)

def rowEncoding (xs : List ℚ) := (xs.map ratWord).flatten

theorem table_read (rows : List (List ℚ)) (n : ℕ) (width : ∀ row ∈ rows,row.length=n)
    (tail : List Bool) :
    readMany (readMany readRational n) rows.length ((rows.map rowEncoding).flatten++tail) = some (rows,tail) := by
  induction rows with
  | nil => rfl
  | cons x rows ih =>
    have w := width x (by simp)
    have one (bits) := readMany_words readRational ratWord readRational_word x bits
    rw [w] at one
    have later := ih (fun row mem => width row (List.mem_cons_of_mem _ mem))
    simp only [List.length_cons,List.map_cons,List.flatten_cons,List.append_assoc,readMany,rowEncoding]
    rw [one]
    change (readMany (readMany readRational n) rows.length ((rows.map rowEncoding).flatten++tail)).bind
      (fun p => some (x::p.1,p.2))=_
    rw [later]
    rfl

def MetricInput.matrix (I : MetricInput) : List (List ℚ) :=
  List.ofFn fun i : Fin I.n => List.ofFn fun j : Fin I.n => I.d i j

theorem metric_encoding (I : MetricInput) :
    I.encode=frame (encodeNat I.n)++frame (encodeNat I.k)++mask I.clients++mask I.facilities++
      (I.matrix.map rowEncoding).flatten := by
  simp [MetricInput.encode,MetricInput.matrix,rowEncoding,List.map_ofFn,Function.comp_def]

/-- Guard the declared dimension before allocating rows, including on invalid
binary strings. All checked input words contain two masks of length n. -/
def decodeTable (bits : List Bool) : Option Decoded := do
  let (n,s) ← readNatural bits
  let (k,t) ← readNatural s
  if 2*n>t.length then none else
    let C := readMask n (t.take n)
    let u := t.drop n
    let F := readMask n (u.take n)
    let (rows,left) ← readMany (readMany readRational n) n (u.drop n)
    if left.isEmpty then some ⟨n,k,C,F,rows⟩ else none

theorem decodeTable_encode (I : MetricInput) :
    decodeTable I.encode=some ⟨I.n,I.k,I.clients,I.facilities,I.matrix⟩ := by
  have length (S : Finset (Fin I.n)) : (mask S).length=I.n := List.length_ofFn
  let body := (I.matrix.map rowEncoding).flatten
  have width : ∀ r ∈ I.matrix,r.length=I.n := by
    intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    exact List.length_ofFn
  have read := table_read I.matrix I.n width []
  simp only [List.append_nil,MetricInput.matrix,List.length_ofFn] at read
  have enough : ¬2*I.n>(mask I.clients++(mask I.facilities++body)).length := by
    simp only [List.length_append,length]; omega
  have splitMask (S : Finset (Fin I.n)) (rest : List Bool) :
      (mask S++rest).take I.n=mask S ∧ (mask S++rest).drop I.n=rest := by
    have t := List.take_left (l₁:=mask S) (l₂:=rest)
    have e := List.drop_left (l₁:=mask S) (l₂:=rest)
    rw [length S] at t e
    exact ⟨t,e⟩
  rw [metric_encoding]
  simp only [List.append_assoc,decodeTable,readNatural_frame,Bind.bind,Option.bind]
  change (if 2*I.n>(mask I.clients++(mask I.facilities++body)).length then none else _) = _
  rw [if_neg enough,(splitMask I.clients _).1,(splitMask I.clients _).2,(splitMask I.facilities _).1,(splitMask I.facilities _).2]
  simp only [readMask_mask]
  change (readMany (readMany readRational I.n) I.n body).bind _=_
  change readMany (readMany readRational I.n) I.n body=some (I.matrix,[]) at read
  rw [read]
  rfl

#print axioms decodeTable_encode
end KMeansHistory
