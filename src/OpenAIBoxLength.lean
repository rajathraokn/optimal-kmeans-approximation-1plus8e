import OpenAIBoxMachine

namespace KMeansBoxQuery
open OAI.MetricKMedianRecovery
open BitMachine Ellipsoid

/-- A polynomial bound on the actual binary input to the OpenAI machine.
L bounds the bits of each matrix and right-hand-side entry, and D the box. -/
theorem encoding_length (q : Question) (L D : ℕ)
    (a : ∀ i j, (q.coeff i j).natAbs ≤ 2^L)
    (b : ∀ i, (q.rhs i).natAbs ≤ 2^L) (box : q.bound ≤ 2^D) :
    let field := 3*L+6
    let row := 2*(q.cols*(2*field+2))+1+field
    (encoding q).length ≤ 2*q.cols+1 + (2*q.rows+1 + (2*(D+1)+1 + q.rows*(2*row+2))) := by
  let field := 3*L+6
  let row := 2*(q.cols*(2*field+2))+1+field
  have intWidth (z : ℤ) (hz : z.natAbs ≤ 2^L) : (BinaryRational.encode (z : ℚ)).length ≤ field := by
    apply BinaryRational.encode_height
    exact ⟨by simpa using hz, by simpa using (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1 ≤ 2^L)⟩
  let rows := List.ofFn (fun i => integerRow (q.coeff i) (q.rhs i))
  have rowWidth (i : Fin q.rows) : (BinaryRow.encode (integerRow (q.coeff i) (q.rhs i))).length ≤ row := by
    have coeffWidth := WordList.encode_le_bound
      (List.ofFn (fun j => BinaryRational.encode (q.coeff i j : ℚ))) field (by
        intro w hw
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
        exact intWidth _ (a i j))
    simp only [List.length_ofFn] at coeffWidth
    dsimp only [BinaryRow.encode,integerRow]
    rw [pairBits_length, RationalMatrix.rowEncode_eq]
    change 2*_+1+_ ≤ 2*(q.cols*(2*field+2))+1+field
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 coeffWidth) 1) (intWidth _ (b i))
  have widths := WordList.encode_le_bound (rows.map BinaryRow.encode) row (by
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact rowWidth i)
  simp only [rows,List.length_map,List.length_ofFn] at widths
  have limit := Nat.size_le_size box
  rw [Nat.size_pow,← Nat.size_eq_bits_len q.bound] at limit
  simp only [encoding,BinaryBoundedDecision.pack,pairBits_length,List.length_replicate]
  change 2*q.cols+1 + (2*q.rows+1 + (2*q.bound.bits.length+1 + _)) ≤ _
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 limit) 1) widths) _) _

#print axioms encoding_length
end KMeansBoxQuery
