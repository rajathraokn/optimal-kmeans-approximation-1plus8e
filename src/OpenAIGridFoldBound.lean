import OpenAIGridPick
import OpenAIGridVectorLength
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

theorem advance_bound {D H : ℕ} (b : BlockData) (hu : withinList D H b.1) (hx : withinList D H b.2.1) :
    withinList D (H+2) (advance b).2.1 ∧ (advance b).2.1.length = b.2.1.length := by
  change withinList D (H+2) (pickStep false b) ∧ (pickStep false b).length = _
  unfold pickStep
  simp only [Bool.false_eq_true,ite_false]
  split
  · exact ⟨fun q hq => (hx q hq).mono (by omega),rfl⟩
  · exact step_bound (b.1,b.2.1,b.2.2.1,(active b)[0]?.getD 0,(active b)[1]?.getD 0) hu hx

def runVector (l : List ℕ) (b : BlockData) := l.foldl (fun c _ => advance c) b

theorem prefix_bound {D H : ℕ} (l : List ℕ) (b : BlockData)
    (hu : withinList D H b.1) (hx : withinList D H b.2.1) :
    let a := runVector l b
    a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ a.2.1.length = b.2.1.length ∧ withinList D (H+2*l.length) a.2.1 := by
  induction l generalizing H b with
  | nil => simpa [runVector] using hx
  | cons i l ih =>
    obtain ⟨hstep,len⟩ := advance_bound b hu hx
    obtain ⟨eq₁,eq₂,eq₃,hrest⟩ := ih (advance b) (fun q hq => (hu q hq).mono (by omega)) hstep
    rw [show H+2+2*l.length = H+2*(i::l).length by simp; omega] at hrest
    exact ⟨eq₁,eq₂,eq₃.trans len,hrest⟩

theorem vector_bits (l : List ℕ) (b : BlockData) (N : ℕ) (hl : l.length ≤ N)
    (hu : vectorLength b.1 ≤ N) (hx : vectorLength b.2.1 ≤ N) :
    vectorLength (runVector l b).2.1 ≤ N*(30*N+21) := by
  let D := vectorDen b.1 * vectorDen b.2.1
  have pos : 0 < D := Nat.mul_pos (vectorDen_pos _) (vectorDen_pos _)
  have small : D ≤ 2^(N+N) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((vectorDen_le _).trans (Nat.pow_le_pow_right (by decide) hu))
      ((vectorDen_le _).trans (Nat.pow_le_pow_right (by decide) hx))
  obtain ⟨_,_,len,hw⟩ := prefix_bound (D:=D) (H:=N) l b
    (vector_within _ (dvd_mul_right _ _) hu) (vector_within _ (dvd_mul_left _ _) hx)
  apply (vectorLength_le hw pos small).trans
  rw [len]
  exact Nat.mul_le_mul ((EncodedList.length_le _ _).trans hx) (by omega)

#print axioms vector_bits
end
end KMeansLP.GridEncoding
