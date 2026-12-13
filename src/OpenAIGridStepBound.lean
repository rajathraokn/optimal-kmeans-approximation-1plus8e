import OpenAIGridStepVector
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

/-- Common denominator and magnitude invariant, including malformed inputs. -/
def withinQ (D H : ℕ) (q : ℚ) : Prop := q.den ∣ D ∧ |q| ≤ (2:ℚ)^H
def withinList (D H : ℕ) (xs : List ℚ) : Prop := ∀ q ∈ xs, withinQ D H q

variable {D H : ℕ} {a b : ℚ}

theorem withinQ.mono (ha : withinQ D H a) {K : ℕ} (h : H ≤ K) : withinQ D K a :=
  ⟨ha.1,ha.2.trans (pow_le_pow_right₀ (by norm_num) h)⟩

theorem withinQ.neg (ha : withinQ D H a) : withinQ D H (-a) :=
  by simpa [withinQ] using ha

theorem withinQ.smaller (ha : withinQ D H a) (hb : withinQ D H b) : withinQ D H (smallerQ a b) := by
  unfold smallerQ
  split <;> assumption

theorem withinQ.add (ha : withinQ D H a) (hb : withinQ D H b) : withinQ D (H+1) (a+b) := by
  refine ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd ha.1 hb.1),?_⟩
  rw [pow_succ,mul_two]
  exact (abs_add_le a b).trans (add_le_add ha.2 hb.2)

theorem withinQ.sub (ha : withinQ D H a) (hb : withinQ D H b) : withinQ D (H+1) (a-b) :=
  by simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem withinList.read {xs : List ℚ} (h : withinList D H xs) (i : ℕ) : withinQ D H (atRat xs i) := by
  unfold atRat
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)]
    change withinQ D H 0
    simp [withinQ,show (0:ℚ) ≤ 2^H by positivity]

theorem trial_bound {x : List ℚ} (hx : withinList D H x) (i j : ℕ) {t : ℚ} (ht : withinQ D (H+1) t) :
    withinList D (H+2) (trialVector x i j t) := by
  intro q hq
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
  have b := (hx.read k).mono (Nat.le_succ H)
  split_ifs
  · simpa only [mul_one] using b.add ht
  · simpa only [mul_neg_one] using b.add ht.neg
  · simpa only [mul_zero,add_zero] using b.mono (Nat.le_succ _)

theorem step_bound (v : StepInput) (hu : withinList D H v.1) (hx : withinList D H v.2.1) :
    withinList D (H+2) (stepVector false v) ∧ (stepVector false v).length = v.2.1.length := by
  let i := v.2.2.2.1
  let j := v.2.2.2.2
  have hl := (((hx.read i).mono (Nat.le_succ H)).smaller ((hu.read j).sub (hx.read j))).neg
  have hr := ((hu.read i).sub (hx.read i)).smaller ((hx.read j).mono (Nat.le_succ H))
  constructor
  · unfold stepVector prefer
    split
    · exact trial_bound hx i j hl
    · exact trial_bound hx i j hr
  · unfold stepVector prefer
    split <;> simp [endpoints,trialVector]

#print axioms step_bound
end
end KMeansLP.GridEncoding
