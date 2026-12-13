import OpenAIGridStepBound
/- Rational encoding length follows the format of OpenAI's BinaryRationalHeight.lean
   (231fff3d84657fd4e36282e32c099d048bbe6b68, Apache-2.0, vendor/LICENSE-OpenAI-Math).
   We track one denominator for both complete lists throughout the fold. -/
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

def vectorLength (xs : List ℚ) := (encodeList Ratio.encode xs).length
def vectorDen (xs : List ℚ) := (xs.map Rat.den).prod

theorem ratioLen (q : ℚ) :
    (Ratio.encode q).length = 7 + 2*q.num.natAbs.bits.length + q.den.bits.length := by
  simp only [Ratio.encode,Ratio.parts,Signed.encode,Signed.parts,encodePair_length,encodeBool,List.length_singleton]
  omega

theorem ratioBound (q : ℚ) {H : ℕ} (h : (Ratio.encode q).length ≤ H) :
    q.den ≤ 2^H ∧ |q| ≤ (2:ℚ)^H := by
  rw [ratioLen] at h
  have bound (n : ℕ) (hn : n.bits.length ≤ H) : n ≤ 2^H := by
    rw [Nat.size_eq_bits_len] at hn
    exact (Nat.lt_size_self n).le.trans (Nat.pow_le_pow_right (by decide) hn)
  refine ⟨bound _ (by omega),?_⟩
  have hn : (q.num.natAbs : ℚ) ≤ 2^H := by exact_mod_cast bound q.num.natAbs (by omega)
  calc
    |q| = |(q.num : ℚ)| / (q.den : ℚ) := by
      conv => lhs; rw [←Rat.num_div_den q]
      rw [abs_div,abs_of_nonneg (show (0:ℚ) ≤ q.den by positivity)]
    _ ≤ |(q.num : ℚ)| := div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)
    _ ≤ _ := by simpa using hn

theorem vectorDen_pos (xs : List ℚ) : 0 < vectorDen xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons a xs ih => exact Nat.mul_pos a.den_pos ih

theorem vectorDen_le (xs : List ℚ) : vectorDen xs ≤ 2^vectorLength xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    change a.den * vectorDen xs ≤ _
    refine (Nat.mul_le_mul (ratioBound a le_rfl).1 ih).trans ?_
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold vectorLength
    rw [EncodedList.cons_length]
    omega

theorem vectorDen_mem (xs : List ℚ) (q : ℚ) (hq : q ∈ xs) : q.den ∣ vectorDen xs := by
  induction xs with
  | nil => simp at hq
  | cons a xs ih =>
    change q.den ∣ a.den * vectorDen xs
    rcases List.mem_cons.mp hq with rfl|h
    · exact dvd_mul_right _ _
    · exact (ih h).trans (dvd_mul_left _ _)

theorem vector_within (xs : List ℚ) {D H : ℕ} (hd : vectorDen xs ∣ D) (hl : vectorLength xs ≤ H) :
    withinList D H xs := by
  intro q hq
  exact ⟨(vectorDen_mem xs q hq).trans hd,
    (ratioBound q ((EncodedList.member_length Ratio.encode xs q hq).trans hl)).2⟩

theorem ratioLength_le {D H L : ℕ} {q : ℚ} (hq : withinQ D H q) (pos : 0 < D) (small : D ≤ 2^L) :
    (Ratio.encode q).length ≤ 3*(H+L)+10 := by
  have hd := (Nat.le_of_dvd pos hq.1).trans small
  have hn : q.num.natAbs ≤ 2^(H+L) := by
    have d : (q.den : ℚ) ≤ 2^L := by exact_mod_cast hd
    have m : |q| * (q.den : ℚ) ≤ 2^(H+L) := by
      rw [pow_add]
      exact mul_le_mul hq.2 d (by positivity) (by positivity)
    have he : |q| * (q.den : ℚ) = (q.num.natAbs : ℚ) := by
      have e : q * (q.den : ℚ) = (q.num : ℚ) :=
        ((div_eq_iff (by exact_mod_cast q.den_pos.ne')).mp (Rat.num_div_den q)).symm
      simpa only [abs_mul,abs_of_nonneg (show (0:ℚ) ≤ q.den by positivity),Nat.cast_natAbs,Int.cast_abs] using congrArg abs e
    rw [he] at m
    exact_mod_cast m
  have bits {k t : ℕ} (h : k ≤ 2^t) : k.bits.length ≤ t+1 := by
    rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    rw [pow_succ]
    have : 0 < 2^t := by positivity
    omega
  have a := bits hn
  have b := bits hd
  rw [ratioLen]
  omega

theorem vectorLength_le {D H L : ℕ} {xs : List ℚ} (h : withinList D H xs) (pos : 0 < D) (small : D ≤ 2^L) :
    vectorLength xs ≤ xs.length * (6*(H+L)+21) := by
  induction xs with
  | nil => simp [vectorLength,EncodedList.nil]
  | cons q xs ih =>
    have hq := ratioLength_le (h q (by simp)) pos small
    have ht := ih (fun a ha => h a (by simp [ha]))
    unfold vectorLength at *
    rw [EncodedList.cons_length,List.length_cons,Nat.succ_mul xs.length]
    omega

#print axioms vectorLength_le
#print axioms vectorDen_le
end
end KMeansLP.GridEncoding
