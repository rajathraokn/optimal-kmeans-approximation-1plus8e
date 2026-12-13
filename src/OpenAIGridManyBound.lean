import OpenAIGridBlockRun
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansBundleClosing KMeansChordObjective Polynomial

theorem axis_bound {D H : ℕ} (v : StepInput) (hu : withinList D H v.1) (hx : withinList D H v.2.1) :
    withinList D (H+2) (stepVector true v) ∧ (stepVector true v).length = v.2.1.length := by
  let i := v.2.2.2.1
  have hl := ((hx.read i).mono (Nat.le_succ H)).neg
  have hr := (hu.read i).sub (hx.read i)
  constructor
  · unfold stepVector prefer
    split
    · exact trial_bound hx i i hl
    · exact trial_bound hx i i hr
  · unfold stepVector prefer
    split <;> simp [endpoints,trialVector]

theorem finish_bound {D H : ℕ} (b : BlockData) (hu : withinList D H b.1) (hx : withinList D H b.2.1) :
    withinList D (H+2) (pickStep true b) ∧ (pickStep true b).length = b.2.1.length := by
  unfold pickStep
  simp only [ite_true]
  split
  · exact ⟨fun q hq => (hx q hq).mono (by omega),rfl⟩
  · exact axis_bound (b.1,b.2.1,b.2.2.1,(active b)[0]?.getD 0,(active b)[1]?.getD 0) hu hx

def closeNext (b : BlockData) (ids : List ℕ) : BlockData :=
  (b.1,blockClose (b.1,b.2.1,b.2.2.1,ids),b.2.2)

@[fun_prop] theorem closeNext_poly : Poly (fun v : BlockData × List ℕ => closeNext v.1 v.2) := by
  unfold closeNext
  fun_prop

theorem next_bound {D H : ℕ} (b : BlockData) (ids : List ℕ) (hu : withinList D H b.1)
    (hx : withinList D H b.2.1) :
    withinList D (H+2*ids.length+2) (closeNext b ids).2.1 ∧
      (closeNext b ids).2.1.length = b.2.1.length := by
  let v : BlockData := (b.1,b.2.1,b.2.2.1,ids)
  obtain ⟨first,_,len,h⟩ := prefix_bound (D:=D) (H:=H) ids v hu hx
  have hw : withinList D (H+2*ids.length) (runVector ids v).1 := by
    rw [first]
    exact fun q hq => (hu q hq).mono (by omega)
  obtain ⟨a,c⟩ := finish_bound (runVector ids v) hw h
  exact ⟨a,c.trans len⟩

def closeMany (ls : List (List ℕ)) (b : BlockData) := ls.foldl closeNext b
def blockBits (ls : List (List ℕ)) := (encodeList (encodeList Nat.bits) ls).length

theorem many_bound {D H : ℕ} (ls : List (List ℕ)) (b : BlockData)
    (hu : withinList D H b.1) (hx : withinList D H b.2.1) :
    let a := closeMany ls b
    a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ a.2.1.length = b.2.1.length ∧ withinList D (H+2*blockBits ls) a.2.1 := by
  induction ls generalizing H b with
  | nil => simpa [closeMany,blockBits,EncodedList.nil] using hx
  | cons ids ls ih =>
    obtain ⟨hstep,len⟩ := next_bound b ids hu hx
    obtain ⟨eq₁,eq₂,eq₃,hrest⟩ := ih (closeNext b ids) (fun q hq => (hu q hq).mono (by omega)) hstep
    refine ⟨eq₁,eq₂,eq₃.trans len,?_⟩
    intro q hq
    apply (hrest q hq).mono
    unfold blockBits
    rw [EncodedList.cons_length]
    have := EncodedList.length_le Nat.bits ids
    omega

#print axioms many_bound
end
end KMeansLP.GridEncoding
