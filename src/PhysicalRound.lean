import PhysicalActions

/-! A realized graph has two separately compressed branch laws. The
validated outcomes below use the concrete active and old-copy maps. -/
namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding
open scoped BigOperators Classical
noncomputable section

abbrev Graph (F : Type*) (Δ : ℕ) := Finset (Copy F Δ × Copy F Δ)
abbrev Sample (F : Type*) (Δ : ℕ) := Finset (Copy F Δ) ⊕ Finset (Action F Δ)

universe u
variable {F : Type u} {Δ : ℕ}

def erasedAt (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) : Sample F Δ → Finset (Copy F Δ)
  | .inl raw => eraseBalanced A G raw
  | .inr raw => eraseUnbalanced A G B raw

def resetAt (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) : Sample F Δ → Finset F
  | .inl raw => resetBalanced A G B raw
  | .inr raw => resetUnbalanced A G B raw

def update (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ) :=
  nextActive A (erasedAt A G B w) (resetAt A G B w)

def remain (A orig : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ) :=
  oldSurvivors orig (erasedAt A G B w) (resetAt A G B w)

theorem transition_valid (A orig : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ)
    (size : Δ ≤ A.card) (lineage : orig ⊆ A)
    (degree : ∀ i ∈ A, (inbound A G i).card=Δ ∧ own A i ⊆ inbound A G i) :
    Δ ≤ (update A G B w).card ∧ remain A orig G B w ⊆ update A G B w ∧
    ∀ s, slots Δ s ⊆ A → slots Δ s ⊆ update A G B w := by
  have cause (i : Copy F Δ) (hi : i ∈ erasedAt A G B w) :
      ∃ h ∈ inbound A G i, h.1 ∈ resetAt A G B w := by
    cases w with
    | inl raw => exact balanced_cause A G B raw i hi
    | inr raw => exact unbalanced_cause A G B raw i hi
  refine ⟨mass_persists A _ _ size ?_,old_in_next A orig _ _ lineage,?_⟩
  · rintro ⟨i,hi⟩
    obtain ⟨h,_,hs⟩ := cause i hi
    exact ⟨h.1,hs⟩
  · intro s hs
    exact integral_persists A _ _ G s hs degree cause

/-- Two conditional laws use rational weights. Splitting on the round
type first preserves all fourth moments on the unbalanced branch. -/
def mixBranches (b : Law X) (u : Law Y) : Law (X ⊕ Y) :=
  b.map (fun p => (p.1/2,Sum.inl p.2)) ++ u.map (fun p => (p.1/2,Sum.inr p.2))

private theorem sum_half (xs : List ℚ) : (xs.map (fun a => a/2)).sum=xs.sum/2 := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem total_half {T : Type*} (L : Law T) :
    (L.map (fun x => x.1/2)).sum=(L.map Prod.fst).sum/2 := by
  simpa only [List.map_map,Function.comp_def] using sum_half (L.map Prod.fst)

private theorem mean_half {T : Type*} (L : Law T) (k : T → ℚ) :
    (L.map (fun x => (x.1/2)*k x.2)).sum=mean L k/2 := by
  simp_rw [show ∀ x : ℚ × T, (x.1/2)*k x.2=(x.1*k x.2)/2 by intro x; ring]
  simpa only [mean,List.map_map,Function.comp_def] using sum_half (L.map (fun x => x.1*k x.2))

theorem mix_valid (b : Law X) (u : Law Y) (vb : IsLaw b) (vu : IsLaw u) :
    IsLaw (mixBranches b u) := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; exact div_nonneg (vb.1 v hv) (by norm_num)
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; exact div_nonneg (vu.1 v hv) (by norm_num)
  · simp only [mixBranches,List.map_append,List.map_map,Function.comp_def,List.sum_append]
    rw [total_half b,total_half u,vb.2,vu.2]; norm_num

theorem mix_mean (b : Law X) (u : Law Y) (f : X ⊕ Y → ℚ) :
    mean (mixBranches b u) f=(mean b (fun s => f (.inl s))+mean u (fun s => f (.inr s)))/2 := by
  simp only [mean,mixBranches,List.map_append,List.map_map,Function.comp_def,List.sum_append]
  rw [mean_half b (fun s => f (.inl s)),mean_half u (fun s => f (.inr s))]
  dsimp only [mean]; ring

/-- Small or balanced sources use the base trigger probability; all
negative sources (including each heavy source's chunks) receive the boost. -/
def triggerProb (A : Finset (Copy F Δ)) (G : Graph F Δ) (p φ : ℚ) (e : Action F Δ) :=
  if Δ < (outgoing A G e.1).card then p*(1+φ) else p

private theorem oneBound {T : Type*} (L : Law T) (valid : IsLaw L) (keep erased : T → Prop)
      (no : ∀ x, erased x → ¬keep x) :
      mean L (fun x => flag (keep x))+mean L (fun x => flag (erased x)) ≤ 1 := by
    rw [← mean_add,← mean_one L valid]
    apply mean_mono L valid
    intro x
    by_cases h : erased x
    · simp [flag,h,no x h]
    · by_cases k : keep x <;> simp [flag,h,k]

/-- The survival estimate applies to any pair of rational proposal laws
having the required inclusion moments. -/
theorem survival_of_proposal_moments (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ ℓ : ℚ)
    (hΔ : 0 < Δ) (p0 : 0 ≤ p) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1)
    (clock : p*(Δ:ℚ)=2*ℓ) (ℓ0 : 0 ≤ ℓ)
    (small : 4*(Δ:ℚ)^2*p ≤ 1/2)
    (degree : ∀ i ∈ A, (inbound A G i).card=Δ)
    (b : Law (Finset (Copy F Δ))) (u : Law (Finset (Action F Δ))) (vB : IsLaw b) (vU : IsLaw u)
    (momB : ∀ H ⊆ balanced A G, H.card ≤ 4 → mean b (hit H) = ∏ _e ∈ H, p)
    (momU : ∀ H ⊆ unbalanced A G B, H.card ≤ 4 → mean u (hit H) = ∏ e ∈ H, triggerProb A G p φ e) :
    ∀ orig ⊆ A, ∀ i ∈ orig, mean (mixBranches b u) (fun w => flag (i ∈ remain A orig G B w)) ≤ 1-ℓ/2 := by
  have boostLow : p ≤ p*(1+φ) := by nlinarith only [mul_nonneg p0 φ0]
  have boostHi : p*(1+φ) ≤ 2*p := by nlinarith only [mul_le_mul_of_nonneg_left φ1 p0]
  have pr e : p ≤ triggerProb A G p φ e ∧ triggerProb A G p φ e ≤ p*(1+φ) := by
    unfold triggerProb; split_ifs <;> simp [boostLow]
  intro orig origA i hi
  have hiA := origA hi
  have deg h (hh : h ∈ incoming (balanced A G) (outgoing A G) i) :
      (outgoing A G h).card ≤ Δ ∧ ∀ t ∈ outgoing A G h,
        (incoming (balanced A G) (outgoing A G) t).card ≤ Δ := by
    have mem : h ∈ balanced A G := ((in_incoming ..).mp hh).1
    refine ⟨(Finset.mem_filter.mp mem).2.le,?_⟩
    intro t ht
    have tA : t ∈ A := (Finset.mem_filter.mp ht).1
    apply (Finset.card_le_card ?_).trans (degree t tA).le
    intro x hx
    obtain ⟨b',hr⟩ := (in_incoming ..).mp hx
    exact (in_inbound ..).mpr ⟨(Finset.mem_filter.mp b').1,(Finset.mem_filter.mp hr).2⟩
  let EB := fun (s : Finset (Copy F Δ)) => ∃ h ∈ incoming (balanced A G) (outgoing A G) i, clean (conflicts (balanced A G) (outgoing A G)) h s
  let EU := fun (s : Finset (Action F Δ)) => ∃ e ∈ fires A G B i, e ∈ s
  have erase := fair_target_survival (balanced A G) (outgoing A G) i (unbalanced A G B) (fires A G B i)
    (fires_subset A G B i hiA) b u (fun _ => p) (triggerProb A G p φ) Δ ℓ hΔ ℓ0
    ((partition_degree A G B i hiA).trans (degree i hiA)) deg vB vU p clock small
    (fun _ _ => ⟨p0,by linarith⟩) (fun e _ => ⟨p0.trans (pr e).1,(pr e).2.trans boostHi⟩)
    (fun _ _ => le_rfl) (fun e _ => (pr e).1) momB momU
  have eB := oneBound b vB (fun s => i ∈ remain A orig G B (.inl s)) EB (by
    intro s h; have er := clean_erases A G s i h
    simp [remain,erasedAt,er])
  have eU := oneBound u vU (fun s => i ∈ remain A orig G B (.inr s)) EU (by
    intro s h; have er := fired_erases A G B s i hiA h
    simp [remain,erasedAt,er])
  rw [mix_mean]
  change ℓ/2 ≤ (mean b (fun s => flag (EB s))+mean u (fun s => flag (EU s)))/2 at erase
  linarith only [eB,eU,erase]

/-- For each realized graph, a polynomial-size rational law for the actual
balanced/unbalanced physical transition. Every original target survives
a round with probability at most 1-ℓ/2. -/
theorem compressed_transition (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ ℓ : ℚ)
    (hΔ : 0 < Δ) (p0 : 0 ≤ p) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1)
    (legal : p*(1+φ) ≤ 1) (clock : p*(Δ:ℚ)=2*ℓ) (ℓ0 : 0 ≤ ℓ)
    (small : 4*(Δ:ℚ)^2*p ≤ 1/2)
    (degree : ∀ i ∈ A, (inbound A G i).card=Δ) :
    ∃ b : Law (Finset (Copy F Δ)), ∃ u : Law (Finset (Action F Δ)),
      IsLaw (mixBranches b u) ∧ b.length ≤ (1+(balanced A G).card)^4+1 ∧
      u.length ≤ (1+(unbalanced A G B).card)^4+1 ∧
      (∀ H ⊆ unbalanced A G B, H.card ≤ 4 → mean u (hit H)= ∏ e ∈ H, triggerProb A G p φ e) ∧
      IsLaw b ∧ IsLaw u ∧
      (∀ H ⊆ balanced A G, H.card ≤ 4 → mean b (hit H)= ∏ _e ∈ H, p) ∧
      ∀ orig ⊆ A, ∀ i ∈ orig, mean (mixBranches b u) (fun w => flag (i ∈ remain A orig G B w)) ≤ 1-ℓ/2 := by
  have boostLow : p ≤ p*(1+φ) := by nlinarith only [mul_nonneg p0 φ0]
  have pr e : p ≤ triggerProb A G p φ e ∧ triggerProb A G p φ e ≤ p*(1+φ) := by
    unfold triggerProb; split_ifs <;> simp [boostLow]
  obtain ⟨b,szB,vB,_,momB⟩ := conditional_proposals (balanced A G) (fun _ => p)
    (fun _ _ => ⟨p0,boostLow.trans legal⟩)
  obtain ⟨u,szU,vU,_,momU⟩ := conditional_proposals (unbalanced A G B) (triggerProb A G p φ)
    (fun e _ => ⟨p0.trans (pr e).1,(pr e).2.trans legal⟩)
  refine ⟨b,u,mix_valid b u vB vU,szB,szU,momU,vB,vU,momB,?_⟩
  exact survival_of_proposal_moments A G B p φ ℓ hΔ p0 φ0 φ1 clock ℓ0 small degree b u vB vU momB momU

#print axioms survival_of_proposal_moments
#print axioms transition_valid
#print axioms compressed_transition
end
end KMeansPhysicalCopies
