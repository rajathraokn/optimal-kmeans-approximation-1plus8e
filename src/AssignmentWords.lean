import AssignmentVerifier
namespace KMeansLP
open KMeansHistory Computability
open scoped BigOperators

-- Port (Lean 4.34.1): `DecidableEq (Row _ _)` (a six-fold nested sum) exceeds the default
-- instance-synthesis size; the 4.20.1 build found the same instance with the default.
set_option synthInstance.maxSize 1024

private theorem field_width (n k : ℕ) (cap : n ≤ 2^k) : (encodeNat n).length ≤ k+1 := by
  have pos (x : PosNum) : 2^(encodePosNum x).length ≤ 2*(x:ℕ) := by
    induction x <;> simp [encodePosNum,pow_succ,Nat.cast_ofNat] at * <;> omega
  have aux (x : Num) : (x:ℕ) ≤ 2^k → (encodeNum x).length ≤ k+1 := by
    intro bound
    cases x with
    | zero => simp [encodeNum]
    | pos p =>
      apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      change 2^(encodePosNum p).length ≤ 2^(k+1)
      rw [pow_succ]
      change (p:ℕ) ≤ 2^k at bound
      have := pos p
      omega
  exact aux (n:Num) (by simpa using cap)

def intField (z : ℤ) := decide (z<0) :: frame (encodeNat z.natAbs)

def readIntField : List Bool → Option (ℤ × List Bool)
  | [] => none
  | neg::bits => do
    let (a,t) ← readNatural bits
    return (signedMagnitude neg a,t)

theorem readIntField_field (z : ℤ) (rest : List Bool) :
    readIntField (intField z++rest) = some (z,rest) := by
  simp [intField,readIntField,readNatural_frame,signedMagnitude_self]

def ascending (S : Finset (Fin n)) := S.attach.sort (· ≤ ·)

def columns (C F : Finset (Fin n)) : List (Col C F) :=
  ((ascending C).product (ascending F)).map Sum.inl ++ (ascending F).map Sum.inr

def constraintRows (C F : Finset (Fin n)) : List (Row C F) :=
  let J := ascending C
  let G := ascending F
  let pairs := J.product G
  J.map service ++ pairs.map (fun p => link p.1 p.2) ++ [budget] ++ G.map upper ++
    pairs.map (fun p => xLower p.1 p.2) ++ G.map yLower

private theorem asc_mem {S : Finset (Fin n)} (j : S) : j ∈ ascending S := by simp [ascending]

private theorem column_mem (C F : Finset (Fin n)) (j : Col C F) : j ∈ columns C F := by
  rcases j with ⟨j,f⟩|f <;> simp [columns,asc_mem]

private theorem constraint_mem (C F : Finset (Fin n)) (r : Row C F) : r ∈ constraintRows C F := by
  rcases r with j|⟨j,f⟩|⟨⟩|f|⟨j,f⟩|f
  all_goals simp [constraintRows,service,link,budget,upper,xLower,yLower,asc_mem]

private def readValues {α : Type*} [DecidableEq α] (keys : List α) (vals : List ℤ) (j : α) : ℤ :=
  ((keys.zip vals).lookup j).getD 0

private theorem readValues_map {α : Type*} [DecidableEq α] (keys : List α) (v : α → ℤ)
    (j : α) (mem : j ∈ keys) : readValues keys (keys.map v) j = v j := by
  have packed (xs : List α) : xs.zip (xs.map v) = xs.map (fun a => (a,v a)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  simp [readValues,packed,List.lookup_graph v mem]

/-- Encode a common denominator and the primal and dual integers, in the
order determined by the sorted client and facility indices. -/
def assignmentWord (I : MetricInput) (F : Finset (Fin I.n)) (D : ℕ)
    (u : Col I.clients F → ℤ) (v : Row I.clients F → ℤ) : List Bool :=
  frame (encodeNat D) ++ (((columns I.clients F).map u).map intField).flatten ++
    (((constraintRows I.clients F).map v).map intField).flatten

def parseAssignmentWord (I : MetricInput) (F : Finset (Fin I.n)) (bits : List Bool) :
    Option (ℕ × (Col I.clients F → ℤ) × (Row I.clients F → ℤ)) := do
  let cols := columns I.clients F
  let rows := constraintRows I.clients F
  let (D,more) ← readNatural bits
  let (xs,rest) ← readMany readIntField cols.length more
  let (ys,tail) ← readMany readIntField rows.length rest
  if tail.isEmpty then some (D,readValues cols xs,readValues rows ys) else none

theorem parse_assignmentWord (I : MetricInput) (F : Finset (Fin I.n)) (D : ℕ)
    (u : Col I.clients F → ℤ) (v : Row I.clients F → ℤ) :
    parseAssignmentWord I F (assignmentWord I F D u v) = some (D,u,v) := by
  let cs := columns I.clients F
  let rs := constraintRows I.clients F
  have front := readMany_words readIntField intField readIntField_field (cs.map u) (((rs.map v).map intField).flatten)
  have last := readMany_words readIntField intField readIntField_field (rs.map v) []
  simp only [List.length_map,List.append_nil] at front last
  have pu : readValues cs (cs.map u) = u := funext fun j => readValues_map cs u j (column_mem _ _ j)
  have pv : readValues rs (rs.map v) = v := funext fun i => readValues_map rs v i (constraint_mem _ _ i)
  simp only [assignmentWord,parseAssignmentWord,List.append_assoc,readNatural_frame,Option.bind_some]
  change ((readMany readIntField cs.length _).bind _) = _
  rw [front]
  change ((readMany readIntField rs.length (((rs.map v).map intField).flatten)).bind _) = _
  rw [last]
  change some (D,readValues cs (cs.map u),readValues rs (rs.map v)) = _
  rw [pu,pv]

def verifyAssignmentWord (I : MetricInput) (F : Finset (Fin I.n)) (bits : List Bool) : Bool :=
  match parseAssignmentWord I F bits with
  | none => false
  | some (D,u,v) => verifyAssignment I F D u v

theorem verify_word_eq (I : MetricInput) (F : Finset (Fin I.n)) (D : ℕ)
    (u : Col I.clients F → ℤ) (v : Row I.clients F → ℤ) :
    verifyAssignmentWord I F (assignmentWord I F D u v) = verifyAssignment I F D u v := by
  simp [verifyAssignmentWord,parse_assignmentWord]

private theorem field_list_bound {α : Type*} (xs : List α) (f : α → List Bool) (bound : ℕ)
    (h : ∀ i, (f i).length ≤ bound) : (xs.map f).flatten.length ≤ xs.length*bound := by
  induction xs with
  | nil => simp
  | cons a xs ih => have := h a; simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

/-- A polynomial upper bound on the number of actual bits in a complete
primal/dual optimality witness for an input of length N. -/
def certificateWordLength (N : ℕ) := (3*N^2+4*N+2)*(2*assignmentExponent N+4)

theorem verify_word_complete (I : MetricInput) (F : Finset (Fin I.n)) (f : F) :
    ∃ bits : List Bool, bits.length ≤ certificateWordLength I.encode.length ∧ verifyAssignmentWord I F bits = true := by
  obtain ⟨D,u,v,_,db,ub,vb,good⟩ := verifyAssignment_complete I F f
  refine ⟨assignmentWord I F D u v,?_,(verify_word_eq ..).trans good⟩
  let N := I.encode.length
  let w := assignmentExponent N
  let t := 2*w+4
  have len (z : ℤ) (hb : z.natAbs ≤ 2^w) : (intField z).length ≤ t := by
    simp only [intField,List.length_cons,frame_length]
    have := field_width _ _ hb
    dsimp [t]; omega
  have dlen : (frame (encodeNat D)).length ≤ t := by
    rw [frame_length]
    have := field_width _ _ db
    change (encodeNat D).length ≤ w+1 at this
    dsimp [t]; omega
  let cs := columns I.clients F
  let rs := constraintRows I.clients F
  have c := field_list_bound cs (fun j => intField (u j)) t (fun j => len _ (ub j))
  have r := field_list_bound rs (fun i => intField (v i)) t (fun i => len _ (vb i))
  have fc (S : Finset (Fin I.n)) : S.card ≤ N :=
    (show S.card ≤ I.n by simpa using Finset.card_le_univ S).trans I.dimension_length
  have alen (S : Finset (Fin I.n)) : (ascending S).length = S.card := by simp [ascending]
  have plen : ((ascending I.clients).product (ascending F)).length = I.clients.card*F.card :=
    (List.length_product (ascending I.clients) (ascending F)).trans (by rw [alen,alen])
  have total : 1+cs.length+rs.length ≤ 3*N^2+4*N+2 := by
    simp only [cs,rs,columns,constraintRows,List.length_append,List.length_map,
      plen,alen,List.length_cons,List.length_nil]
    have pa := fc I.clients
    have pb := fc F
    have pp := Nat.mul_le_mul pa pb
    nlinarith
  apply le_trans _ (Nat.mul_le_mul_right t total)
  simp only [assignmentWord,List.length_append,List.map_map,Function.comp_def]
  change (frame (encodeNat D)).length + _ + _ ≤ (1+cs.length+rs.length)*t
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add dlen c) r

/-- Decode certified numbers into the assignment structure used by grid
construction. The returned primal and dual data are computed from the word. -/
def assignmentFromWord (I : MetricInput) (F : Finset (Fin I.n)) (word : List Bool) :
    Option (Assignment (fun (j : I.clients) (i : F) => I.d j.val i.val) I.k) := do
  let (D,u,v) ← parseAssignmentWord I F word
  if ok : verifyAssignment I F D u v = true then
    let h := verifyAssignment_sound I F D u v ok
    some (from_matrix _ _ _ _ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else none

theorem assignmentFromWord_accepts (I : MetricInput) (F : Finset (Fin I.n)) (word : List Bool) :
    (assignmentFromWord I F word).isSome = verifyAssignmentWord I F word := by
  cases h : parseAssignmentWord I F word with
  | none => simp [assignmentFromWord,verifyAssignmentWord,h]
  | some p =>
    rcases p with ⟨D,u,v⟩
    by_cases ok : verifyAssignment I F D u v = true <;>
      simp [assignmentFromWord,verifyAssignmentWord,h,ok]

/-- Binary verifier taking the metric encoding, a candidate restriction mask,
and the optimality certificate as three finite bit words. -/
def verifyEncodedAssignment (metric restriction certificate : List Bool) : Bool :=
  match decodeInput metric with
  | none => false
  | some I =>
    let F := readMask I.n restriction
    decide (restriction.length = I.n ∧ F ⊆ I.facilities ∧ F.Nonempty) &&
      verifyAssignmentWord I F certificate

theorem verifyEncodedAssignment_iff (I : MetricInput) (F : Finset (Fin I.n)) (word : List Bool) :
    verifyEncodedAssignment I.encode (mask F) word = true ↔
      F ⊆ I.facilities ∧ F.Nonempty ∧ (assignmentFromWord I F word).isSome = true := by
  have len : (mask F).length = I.n := by simp [mask]
  simp [verifyEncodedAssignment,decodeInput_encode,len,readMask_mask,assignmentFromWord_accepts,and_assoc]

theorem verifyEncodedAssignment_complete (I : MetricInput) (F : Finset (Fin I.n))
    (eligible : F ⊆ I.facilities) (ne : F.Nonempty) :
    ∃ word : List Bool, word.length ≤ certificateWordLength I.encode.length ∧
      verifyEncodedAssignment I.encode (mask F) word = true := by
  obtain ⟨f,hm⟩ := ne
  obtain ⟨word,b,ok⟩ := verify_word_complete I F (⟨f,hm⟩ : F)
  exact ⟨word,b,(verifyEncodedAssignment_iff I F word).mpr
    ⟨eligible,⟨f,hm⟩,(assignmentFromWord_accepts I F word).trans ok⟩⟩

#print axioms parse_assignmentWord
#print axioms verify_word_complete
#print axioms verifyEncodedAssignment_iff
#print axioms verifyEncodedAssignment_complete
end KMeansLP
