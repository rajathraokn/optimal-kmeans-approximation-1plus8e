import PhysicalRound
import PivotProposals

namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding
variable {F : Type*} {Δ : ℕ} [LinearOrder (Copy F Δ)] [LinearOrder (Action F Δ)]

private def recipients (A : Finset (Copy F Δ)) (G : Graph F Δ) (h : Copy F Δ) :=
  A.filter fun i => (i,h) ∈ G

private def balancedSet (A : Finset (Copy F Δ)) (G : Graph F Δ) :=
  A.filter fun h => (recipients A G h).card = Δ

private def unbalancedSet (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) : Finset (Action F Δ) :=
  (A \ balancedSet A G).biUnion fun h =>
    if B*(Δ:ℚ) < (recipients A G h).card then (recipients A G h).image fun i => (h,some i)
    else {(h,none)}

private def probability (A : Finset (Copy F Δ)) (G : Graph F Δ) (p φ : ℚ) (e : Action F Δ) :=
  if Δ < (recipients A G e.1).card then p*(1+φ) else p

omit [LinearOrder (Action F Δ)] in
private theorem recipients_eq (A : Finset (Copy F Δ)) (G : Graph F Δ) (h : Copy F Δ) :
    recipients A G h = outgoing A G h := by ext i; simp [recipients,outgoing]

omit [LinearOrder (Action F Δ)] in
private theorem balancedSet_eq (A : Finset (Copy F Δ)) (G : Graph F Δ) :
    balancedSet A G = balanced A G := by ext i; simp [balancedSet,balanced,recipients_eq]

omit [LinearOrder (Action F Δ)] in
private theorem unbalancedSet_eq (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) :
    unbalancedSet A G B = unbalanced A G B := by
  ext e
  simp only [unbalancedSet,unbalanced,balancedSet_eq,Finset.mem_biUnion,Finset.mem_sdiff,recipients_eq]
  apply exists_congr
  intro h
  constructor <;> rintro ⟨mem,he⟩ <;> refine ⟨mem,?_⟩ <;>
    by_cases cap : B*(Δ:ℚ) < (outgoing A G h).card <;> simpa [heavy,mem.1,cap] using he

omit [LinearOrder (Action F Δ)] in
private theorem probability_eq (A : Finset (Copy F Δ)) (G : Graph F Δ) (p φ : ℚ) :
    probability A G p φ = triggerProb A G p φ := by
  funext e
  simp [probability,triggerProb,recipients_eq]

/-- The supports computed on a realized graph. The computed data consist
only of ordered finite sets, rational weights, and the two exact pivot laws. -/
def pivotBranches (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ : ℚ)
    (p0 : 0 ≤ p) (φ0 : 0 ≤ φ) (legal : p*(1+φ) ≤ 1) :
    {laws : Law (Finset (Copy F Δ)) × Law (Finset (Action F Δ)) //
      IsLaw laws.1 ∧ IsLaw laws.2 ∧ laws.1.length ≤ (1+(balanced A G).card)^4+1 ∧
      laws.2.length ≤ (1+(unbalanced A G B).card)^4+1 ∧
      (∀ H ⊆ balanced A G, H.card ≤ 4 → mean laws.1 (hit H) = ∏ _i ∈ H, p) ∧
      (∀ H ⊆ unbalanced A G B, H.card ≤ 4 → mean laws.2 (hit H) = ∏ i ∈ H, triggerProb A G p φ i)} := by
  have p1 : p ≤ 1 := (by nlinarith only [mul_nonneg p0 φ0] : p ≤ p*(1+φ)).trans legal
  have range (e : Action F Δ) : 0 ≤ probability A G p φ e ∧ probability A G p φ e ≤ 1 := by
    unfold probability
    split
    · exact ⟨mul_nonneg p0 (by linarith),legal⟩
    · exact ⟨p0,p1⟩
  let b := KMeansPivot.proposals (balancedSet A G) (fun _ => p) 4 (fun _ _ => ⟨p0,p1⟩)
  let u := KMeansPivot.proposals (unbalancedSet A G B) (probability A G p φ) 4 (fun e _ => range e)
  refine ⟨(b.val,u.val),b.property.2.1,u.property.2.1,?_,?_,?_,?_⟩
  · exact b.property.1.trans_eq (by rw [balancedSet_eq])
  · exact u.property.1.trans_eq (by rw [unbalancedSet_eq])
  · intro H sub small
    exact b.property.2.2.2 H (balancedSet_eq A G ▸ sub) small
  · intro H sub small
    exact (u.property.2.2.2 H (unbalancedSet_eq A G B ▸ sub) small).trans
      (Finset.prod_congr rfl fun i _ => congrFun (probability_eq A G p φ) i)

/-- The physical survival inequality for these specific computed supports. -/
theorem pivot_survival (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ ℓ : ℚ)
    (hΔ : 0 < Δ) (p0 : 0 ≤ p) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1)
    (legal : p*(1+φ) ≤ 1) (clock : p*(Δ:ℚ) = 2*ℓ) (ℓ0 : 0 ≤ ℓ)
    (small : 4*(Δ:ℚ)^2*p ≤ 1/2) (degree : ∀ i ∈ A, (inbound A G i).card = Δ) :
    let laws := (pivotBranches A G B p φ p0 φ0 legal).val
    ∀ orig ⊆ A, ∀ i ∈ orig, mean (mixBranches laws.1 laws.2) (fun w => flag (i ∈ remain A orig G B w)) ≤ 1-ℓ/2 := by
  let z := pivotBranches A G B p φ p0 φ0 legal
  exact survival_of_proposal_moments A G B p φ ℓ hΔ p0 φ0 φ1 clock ℓ0 small degree
    z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2.2.2.1 z.property.2.2.2.2.2

#print axioms pivotBranches
#print axioms pivot_survival
end KMeansPhysicalCopies
