import PhysicalProbabilities
import BatchCollisions
/-! Average the verified physical zero/single cases against the actual
finite rational action law, retaining a uniform second-order collision
allowance. -/
namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding KMeansHistory
open scoped BigOperators Classical
noncomputable section

private theorem index_sum {T : Type*} (L : List T) (f : T → ℝ) :
    ∑ i : Fin L.length, f (L.get i) = (L.map f).sum := by
  rw [← List.sum_ofFn, ← List.ofFn_get L] at *
  simp

private theorem event_index {T : Type*} (L : KMeansHistory.Law T) (event : T → Prop) :
    (∑ i : Fin L.atoms.length, if event (L.atoms.get i).2 then ((L.atoms.get i).1:ℝ) else 0) =
      (mean L.atoms (fun w => flag (event w)) : ℝ) := by
  rw [index_sum L.atoms (fun v => if event v.2 then (v.1:ℝ) else 0)]
  unfold mean
  push_cast
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  by_cases h : event p.2 <;> simp [h,flag]

/-- A finite universe Q can include impossible events. This version
takes expectation over the list atoms directly, preserving repeated
states and zero-weight entries. -/
theorem law_collisions {T E : Type*} [DecidableEq E] (L : KMeansHistory.Law T)
    (Q : Finset E) (selected : T → Finset E) (event : E → T → Prop)
    (sub : ∀ w, selected w ⊆ Q) (eq : ∀ e ∈ Q, ∀ w, e ∈ selected w ↔ event e w)
    (change : T → ℝ) (score : E → ℝ) (a err pair H : ℝ)
    (nn : 0 ≤ H) (pnn : 0 ≤ pair)
    (up : ∀ w, change w ≤ H) (scores : ∀ e ∈ Q, |score e| ≤ H)
    (zero : ∀ w, selected w=∅ → change w ≤ 0)
    (single : ∀ w e, selected w={e} → change w ≤ score e)
    (marginal : ∀ e ∈ Q, |(mean L.atoms (fun w => flag (event e w)):ℝ)-a| ≤ err)
    (pairs : ∀ e f, e ≠ f → (mean L.atoms (fun w => flag (event e w ∧ event f w)):ℝ) ≤ pair) :
    expect L change ≤ a*(∑ e ∈ Q, score e)+H*Q.card*err+(3/2:ℝ)*H*(Q.card:ℝ)^2*pair := by
  let W := Fin L.atoms.length
  let E' := {e // e ∈ Q}
  let raw := fun i : W => (L.atoms.get i).2
  let wt := fun i : W => ((L.atoms.get i).1:ℝ)
  let A := fun i : W => Q.attach.filter (fun v => v.val ∈ selected (raw i))
  have lift (i : W) : (A i).image Subtype.val=selected (raw i) := by
    ext e
    constructor
    · intro he
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hv).2
    · intro he
      let v : E' := ⟨e,sub _ he⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_attach ..,he⟩,rfl⟩
  have mem (i : W) (v : E') : v ∈ A i ↔ event v.val (raw i) := by
    exact ⟨fun hv => (eq _ v.property _).mp (Finset.mem_filter.mp hv).2,
      fun ev => Finset.mem_filter.mpr ⟨Finset.mem_attach ..,(eq _ v.property _).mpr ev⟩⟩
  have wtNN (w : W) : 0 ≤ wt w := by
    dsimp only [wt]; exact_mod_cast L.nonneg (L.atoms.get w) (List.get_mem ..)
  have ms (v : E') : |(∑ i : W, if v ∈ A i then wt i else 0)-a| ≤ err := by
    simp_rw [mem]
    rw [event_index L (event v.val)]
    exact marginal _ v.property
  have ps (v u : E') : (∑ i : W, if v ∈ A i ∧ u ∈ A i ∧ v ≠ u then wt i else 0) ≤ pair := by
    by_cases ne : v = u
    · subst u; simpa using pnn
    · have equiv i : (v ∈ A i ∧ u ∈ A i ∧ v ≠ u) ↔ event v.val (raw i) ∧ event u.val (raw i) :=
        ⟨fun h => ⟨(mem i v).mp h.1,(mem i u).mp h.2.1⟩,fun h => ⟨(mem i v).mpr h.1,(mem i u).mpr h.2,ne⟩⟩
      simp_rw [equiv]
      have j := event_index L (fun w => event v.val w ∧ event u.val w)
      apply le_trans _ (pairs _ _ (fun h => ne (Subtype.ext h)))
      rw [← j]
      apply Finset.sum_le_sum
      intro i _
      by_cases yes : event v.val (raw i) ∧ event u.val (raw i)
      · simp only [raw,wt] at yes ⊢
        simp only [yes,if_true,le_refl]
      · simp only [raw,wt] at yes ⊢
        simp only [yes,if_false,le_refl]
  have cmp := KMeansPhysicalBatch.expected_collisions wt A (fun w => change (raw w))
    (fun v : E' => score v.val) a H wtNN nn (fun w => up _) (fun v => scores _ v.property)
    (fun w h => zero _ (by simpa [h] using (lift w).symm))
    (fun w v h => single _ v.val (by simpa [h] using (lift w).symm))
  have s1 := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => ms v)
  have s2 := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => Finset.sum_le_sum (s:=Finset.univ) (fun u _ => ps v u))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at s1 s2
  have card : Fintype.card E' = Q.card := Fintype.card_coe _
  rw [card] at s1 s2
  have lhs : (∑ w : W, wt w*change (raw w))=expect L change :=
    index_sum L.atoms (fun v => (v.1:ℝ)*change v.2)
  have scoreQ : (∑ v : E', score v.val) = ∑ e ∈ Q, score e := Finset.sum_attach _ _
  rw [lhs,scoreQ] at cmp
  dsimp only at cmp
  linarith only [cmp,mul_le_mul_of_nonneg_left s1 nn,
    mul_le_mul_of_nonneg_left s2 (show 0≤(3/2:ℝ)*H by positivity)]

#print axioms law_collisions
end
end KMeansPhysicalCopies
