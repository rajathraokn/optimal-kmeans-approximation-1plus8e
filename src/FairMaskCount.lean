import OpenAIComputedMetricGuarantee
import RandomizedMetricKMeansTarget
namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansRuntime.Sampler
open scoped Classical
noncomputable section

/-- Turn equality with a fair finite law into the two literal seed clauses of
the encoded target, for any bit program realizing that law. -/
theorem mask_count_of_average {ε : ℝ} (I : MetricInput) (law : Law (Option (Finset (Fin I.n))))
    (timeout : eventMass law Option.isNone ≤ 1/3)
    (hsound : ∀ w T, (w,some T) ∈ law.atoms → I.goodKMeansMask ε (mask T))
    (L : ℕ) (col : (Fin L → Bool) → Option (List Bool))
    (hlaw : ∀ S : Option (List Bool) → ℝ, (∑ s : Fin L → Bool, S (col s))/(2:ℝ)^L =
      expect law (fun o => S (o.map mask))) :
    let out := fun s => (col s).getD []
    (∀ s, out s = [] ∨ I.goodKMeansMask ε (out s)) ∧
      2 * Fintype.card (Fin L → Bool) ≤ 3 * (Finset.univ.filter (fun s => out s ≠ [])).card := by
  intro out
  -- hence every seed returns a good mask or times out
  let bad : Option (List Bool) → ℝ := fun o =>
    if ∃ w, o = some w ∧ ¬ I.goodKMeansMask ε w then 1 else 0
  have hbad : ∀ o, 0 ≤ bad o := fun o => by
    show 0 ≤ (if ∃ w, o = some w ∧ ¬ I.goodKMeansMask ε w then (1:ℝ) else 0)
    split_ifs <;> norm_num
  have hzero : expect law (fun o => bad (o.map mask)) = 0 := by
    apply expect_eq_zero
    rintro ⟨w, o⟩ ha
    cases o with
    | none =>
      show (if ∃ w, (none : Option (List Bool)) = some w ∧ ¬ I.goodKMeansMask ε w
        then (1:ℝ) else 0) = 0
      rw [ite_eq_right]
      rintro ⟨w', hw', _⟩
      cases hw'
    | some T =>
      have good := hsound w T ha
      show (if ∃ w', some (mask T) = some w' ∧ ¬ I.goodKMeansMask ε w'
        then (1:ℝ) else 0) = 0
      rw [ite_eq_right]
      rintro ⟨w', hw', hng⟩
      cases hw'
      exact hng good
  have hsum : ∑ s : Fin L → Bool, bad (col s) = 0 := by
    have h := hlaw bad
    rw [hzero, div_eq_zero_iff] at h
    rcases h with h | h
    · exact h
    · exact absurd h (by positivity)
  have hgood : ∀ s w, col s = some w → I.goodKMeansMask ε w := by
    intro s w hw
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hbad (col s))).mp hsum s
      (Finset.mem_univ s)
    by_contra hng
    have h1 : bad (col s) = 1 := by
      show (if ∃ w, col s = some w ∧ ¬ I.goodKMeansMask ε w then (1:ℝ) else 0) = 1
      rw [ite_eq_left ⟨w, hw, hng⟩]
    rw [h1] at h0
    exact one_ne_zero h0
  have hout : ∀ s, out s = (col s).getD [] := fun s => rfl
  refine ⟨fun s => ?_, ?_⟩
  · rw [hout]
    cases h : col s with
    | none => exact Or.inl rfl
    | some w => exact Or.inr (hgood s w h)
  · -- the seeds that time out
    have hnone : (∑ s : Fin L → Bool, (if (col s).isNone then (1:ℝ) else 0)) / (2:ℝ)^L ≤ 1/3 := by
      have h := hlaw (fun o => if o.isNone then (1:ℝ) else 0)
      rw [h]
      have e : (fun o : Option (Finset (Fin I.n)) =>
          if (o.map mask).isNone then (1:ℝ) else 0) = (fun o => if o.isNone then 1 else 0) := by
        funext o
        cases o <;> rfl
      rw [e]
      exact timeout
    rw [Finset.sum_boole] at hnone
    have hcard : Fintype.card (Fin L → Bool) = 2^L := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have h3 : 3 * (Finset.univ.filter (fun s : Fin L → Bool => (col s).isNone)).card ≤ 2^L := by
      have h2 : (0:ℝ) < 2^L := by positivity
      rw [div_le_iff₀ h2] at hnone
      have h4 : (3:ℝ) * ((Finset.univ.filter (fun s : Fin L → Bool => (col s).isNone)).card : ℝ) ≤
          (2:ℝ)^L := by linarith
      exact_mod_cast h4
    have hfilter : Finset.univ.filter (fun s : Fin L → Bool => out s ≠ []) =
        Finset.univ.filter (fun s : Fin L → Bool => ¬ (col s).isNone) := by
      apply Finset.filter_congr
      intro s _
      rw [hout]
      cases h : col s with
      | none => simp
      | some w =>
        have hl : w.length = I.n := (hgood s w h).1
        have hw : w ≠ [] := by
          intro hw
          rw [hw] at hl
          exact absurd hl.symm (Nat.ne_of_gt (metricInput_n_pos I))
        simp [hw]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin L → Bool))) (fun s => (col s).isNone)
    rw [Finset.card_univ, hcard] at hsplit
    rw [hfilter, hcard]
    omega

#print axioms mask_count_of_average
end
end KMeansPhysicalCopies.GeneratedHistory
