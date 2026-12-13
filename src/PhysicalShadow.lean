import PhysicalPotential
/-! An explicit analysis-only retention rule for the physical batch.
The frozen-time zero- and one-relevant-action inequalities are evaluated
on the same outcome that erases and resets the physical slots. -/
namespace KMeansPhysicalCopies
open KMeansSquared
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

def chosen (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) : Sample F Δ → Finset (Action F Δ)
  | .inl raw => (balanceSelect A G raw).image (fun h => (h,none))
  | .inr raw => raw ∩ unbalanced A G B

def forcedSites (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) :=
  (heavy A G B).image Prod.fst

theorem erased_by_chosen (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ) :
    erasedAt A G B w = (chosen A G B w).biUnion (chunk A G) := by
  cases w with
  | inl raw => ext i; simp [erasedAt,eraseBalanced,chosen,chunk]
  | inr raw => rfl

theorem reset_by_chosen (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ) :
    resetAt A G B w = forcedSites A G B ∪ (chosen A G B w).image (fun e => e.1.1) := by
  cases w with
  | inl raw =>
    ext i
    simp [resetAt,resetBalanced,chosen,forcedSites,Finset.image_union]
  | inr raw => rfl

theorem chosen_source (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (e : Action F Δ) (selected : e ∈ chosen A G B w) :
    e.1 ∈ A ∧ (e.2=none ∨ e.1.1 ∈ forcedSites A G B) := by
  cases w with
  | inl raw =>
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp selected
    have bal : h ∈ balanced A G := (Finset.mem_filter.mp hh).1
    exact ⟨(Finset.mem_filter.mp bal).1,.inl rfl⟩
  | inr raw =>
    obtain ⟨h,hh,mem⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp selected).2
    have active := (Finset.mem_sdiff.mp hh).1
    split_ifs at mem with heavyH
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
      exact ⟨active,.inr (Finset.mem_image_of_mem _ heavyH)⟩
    · obtain rfl := Finset.mem_singleton.mp mem
      exact ⟨active,.inl rfl⟩

def relevantSet (S : Finset (Copy F Δ)) (A : Finset (Copy F Δ)) (G : Graph F Δ)
    (actions : Finset (Action F Δ)) :=
  actions.filter (fun e => e.1 ∈ S ∨ (S ∩ chunk A G e).Nonempty)

/-- Only chunks of relevant selected actions can remove old slots when
no forced site contains an old copy. The equality accounts for resets
as well as for explicit erasures. -/
theorem relevant_remaining (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (live : S ⊆ A) (ownEdge : ∀ i ∈ A, own A i ⊆ inbound A G i)
    (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G B) :
    remain A S G B w = S \ (relevantSet S A G (chosen A G B w)).biUnion (chunk A G) := by
  ext i
  constructor
  · intro hm
    obtain ⟨⟨hi,ne⟩,_⟩ := (mem_old ..).mp hm
    refine Finset.mem_sdiff.mpr ⟨hi,?_⟩
    intro hit
    obtain ⟨e,he,hc⟩ := Finset.mem_biUnion.mp hit
    apply ne
    rw [erased_by_chosen]
    exact Finset.mem_biUnion.mpr ⟨e,(Finset.mem_filter.mp he).1,hc⟩
  · intro hm
    obtain ⟨hi,notHit⟩ := Finset.mem_sdiff.mp hm
    have misses (e : Action F Δ) (he : e ∈ chosen A G B w) : i ∉ chunk A G e := by
      intro inc
      have relevant : e ∈ relevantSet S A G (chosen A G B w) :=
        Finset.mem_filter.mpr ⟨he,.inr ⟨i,Finset.mem_inter.mpr ⟨hi,inc⟩⟩⟩
      exact notHit (Finset.mem_biUnion.mpr ⟨e,relevant,inc⟩)
    apply (mem_old ..).mpr
    refine ⟨⟨hi,?_⟩,?_⟩
    · rw [erased_by_chosen]
      rintro hit
      obtain ⟨e,he,inc⟩ := Finset.mem_biUnion.mp hit
      exact misses e he inc
    · rw [reset_by_chosen]
      rintro alt
      rcases Finset.mem_union.mp alt with force | selected
      · exact clear i hi force
      obtain ⟨e,he,site⟩ := Finset.mem_image.mp selected
      obtain ⟨active,ordinary|force⟩ := chosen_source A G B w e he
      · have ownH : e.1 ∈ own A i := Finset.mem_inter.mpr ⟨active,(mem_slots ..).mpr site⟩
        have out : i ∈ outgoing A G e.1 :=
          Finset.mem_filter.mpr ⟨live hi,((in_inbound ..).mp (ownEdge i (live hi) ownH)).2⟩
        exact misses e he (by simpa only [chunk,ordinary] using out)
      · exact clear i hi (site ▸ force)

/-- For each selected internal source, apply the manuscript's strict
retention test at the pre-round coefficient. The tests commute. -/
def shadowNext (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (price : F → ℝ) (a : ℝ) :=
  (remain A S G B w).filter (fun i =>
    ∀ e ∈ relevantSet S A G (chosen A G B w), e.1 ∈ S → a*price i.1 < price e.1.1)

theorem shadow_sub_remain (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (price : F → ℝ) (a : ℝ) :
    shadowNext A S G B w price a ⊆ remain A S G B w := Finset.filter_subset ..

/-- An analysis discard requires a physical loss from the old set: each
internal selected source either erases itself or its facility is forced. -/
theorem shadow_guard (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (price : F → ℝ) (a : ℝ)
    (untouched : remain A S G B w = S) : shadowNext A S G B w price a = S := by
  unfold shadowNext
  rw [untouched]
  apply Finset.filter_true_of_mem
  intro i _ e he internal
  have selected := (Finset.mem_filter.mp he).1
  have lost : e.1 ∉ remain A S G B w := by
    intro stay
    have reset := (mem_old ..).mp stay
    apply reset.2
    rw [reset_by_chosen]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ selected)
  exact (lost (by rwa [untouched])).elim

theorem shadow_empty (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (price : F → ℝ) (a : ℝ) (live : S ⊆ A) (ownEdge : ∀ i ∈ A, own A i ⊆ inbound A G i)
    (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G B)
    (zero : relevantSet S A G (chosen A G B w)=∅) : shadowNext A S G B w price a = S := by
  simp [shadowNext,relevant_remaining A S G B w live ownEdge clear,zero]

theorem shadow_single (A S : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (price : F → ℝ) (a : ℝ) (live : S ⊆ A) (ownEdge : ∀ i ∈ A, own A i ⊆ inbound A G i)
    (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G B)
    (e : Action F Δ) (one : relevantSet S A G (chosen A G B w)={e}) :
    shadowNext A S G B w price a =
      if e.1 ∈ S then cheapSurvivors S (chunk A G e) (fun i => price i.1) a (price e.1.1)
      else S \ chunk A G e := by
  by_cases internal : e.1 ∈ S <;>
    simp [shadowNext,relevant_remaining A S G B w live ownEdge clear,one,internal,cheapSurvivors]


/-- Per-action score for (17), expressed using the actual source and
the intersection of its target chunk with the current analysis support. -/
def actionScore (A S : Finset (Copy F Δ)) (G : Graph F Δ) (price : F → ℝ)
    (g m B b : ℝ) (e : Action F Δ) :=
  let c := fun (i : Copy F Δ) => price i.1
  let a := 1+m+B*oldMass g S
  let E := chunk A G e
  let D := S ∩ E
  let δ := oldMass g D
  let Y := oldCost g c D
  if e.1 ∈ S then price e.1.1 - (∑ i ∈ S \ E, g*max (price e.1.1-a*c i) 0) -
    frozenValue g m B b c S
  else δ*min b (price e.1.1)-a*Y-B*δ*(oldCost g c S-Y)

/-- The zero/single hypotheses used by the collision bound now hold
for the physical post-state, including all extraneous resets. -/
theorem frozen_batch_cases (A S : Finset (Copy F Δ)) (G : Graph F Δ) (threshold : ℚ)
    (w : Sample F Δ) (price : F → ℝ) (g m B radiusCap : ℝ)
    (hg : 0 ≤ g) (hB : 0 ≤ B) (unit : oldMass g S ≤ 1) (nonneg : ∀ i ∈ S, 0 ≤ price i.1)
    (hd : 0 < Δ) (size : Δ ≤ A.card) (live : S ⊆ A)
    (degree : ∀ i ∈ A, (inbound A G i).card=Δ ∧ own A i ⊆ inbound A G i)
    (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G threshold) :
    let a := 1+m+B*oldMass g S
    let before := physicalCap A radiusCap price
    let after := physicalCap (update A G threshold w) radiusCap price
    let core := shadowNext A S G threshold w price a
    let val := fun state cap => frozenValue g m B cap (fun (i : Copy F Δ) => price i.1) state
    let selected := relevantSet S A G (chosen A G threshold w)
    (selected=∅ → val core after-val S before ≤ 0) ∧
    ∀ e, selected={e} → val core after-val S before ≤ actionScore A S G price g m B before e := by
  let a := 1+m+B*oldMass g S
  let before := physicalCap A radiusCap price
  let after := physicalCap (update A G threshold w) radiusCap price
  let c := fun (i : Copy F Δ) => price i.1
  have caps := round_caps A G threshold w hd size degree radiusCap price
  have ownEdge := fun i hi => (degree i hi).2
  constructor
  · intro no
    rw [shadow_empty A S G threshold w price a live ownEdge clear no]
    dsimp only [frozenValue,potential]
    linarith only [mul_le_mul_of_nonneg_left caps.1 (sub_nonneg.mpr unit)]
  · intro e one
    have relevant : e ∈ relevantSet S A G (chosen A G threshold w) := one ▸ Finset.mem_singleton_self e
    have sel := (Finset.mem_filter.mp relevant).1
    have site : e.1.1 ∈ resetAt A G threshold w := by
      rw [reset_by_chosen]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ sel)
    have capE := caps.2 e.1.1 site
    rw [shadow_single A S G threshold w price a live ownEdge clear e one]
    by_cases inside : e.1 ∈ S
    · simp only [inside,if_pos,actionScore,ite_true]
      have h := internal_action S (chunk A G e) c g m B after (price e.1.1) hg hB unit nonneg capE
      exact sub_le_sub_right h _
    · simp only [inside,if_neg,actionScore,ite_false]
      exact external_action S (chunk A G e) c g m B before after (price e.1.1) hg unit (le_min caps.1 capE)

#print axioms frozen_batch_cases

#print axioms relevant_remaining
#print axioms shadow_guard
#print axioms shadow_single
end
end KMeansPhysicalCopies
