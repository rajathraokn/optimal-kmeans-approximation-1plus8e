import ClipHandoff
import EstimatorBridge

/-! Composition from realized Stage A counts into the prepared physical
state of the repeated-round algorithm. -/
namespace KMeansPreparedGrid
open KMeansLinkedGrid KMeansStarPlan KMeansClipHandoff KMeansStageB KMeansGridHandoff KMeansInitialSlots
open KMeansGridEstimator
open scoped BigOperators
variable {ι J κ R : Type*} [LinearOrder ι] [LinearOrder J] [LinearOrder κ] [DecidableEq R]

/-- Concrete conjunction for the initial round state. The upstream prices
in the last hypothesis are the *starting* Stage B charges, prior to every
Stage B coordinate move. The construction preserves each clipped quota. -/
theorem prepared_from_activations (C : Finset J) (F : Finset ι) (S : Finset κ)
    (owner : ι → Option κ) (y : Point ι) (d k : ℕ) (hd : 0<d) (even : Even d)
    (o : ι → ℕ) (a : κ → ℕ) (c : κ → ℚ) (γ : ℚ)
    (price : J → Point ι) (p : J → Plan ι R) (limit : ℚ)
    (maps : ∀ i ∈ F,owner i ∈ S.insertNone) (hy : ∀ i ∈ F,0≤y i)
    (positive : ∀ s ∈ S,0 < mass F owner y s) (bound : ∀ i ∈ pieces F owner none,o i≤d)
    (raw : rawMass F S owner d o a ≤ k-γ*(∑ s ∈ S,c s)+3/d)
    (small : ∀ s ∈ S,(1+γ)*c s ≤ 1/4)
    (penalty : 4*(∑ s ∈ S,((a s:ℚ)/d-(1+γ)*c s)^2)≤γ*(∑ s ∈ S,c s))
    (w : ∀ j ∈ C, weightsValid (p j)) (hp : ∀ j ∈ C, ∀ i ∈ F, 0 ≤ price j i)
    (sup : ∀ j ∈ C, supplied F (blocks F S owner) (1/(d:ℚ)) (handoff F owner y d o a) (price j) (p j))
    (budget : (∑ j ∈ C,startClient F (1/(d:ℚ)) (handoff F owner y d o a) (price j) (p j))≤limit) :
    let n := outputCounts C F d (handoff F owner y d o a) price p (blocks F S owner)
    (active F n d).card ≤ k*d+3 ∧
    (∀ i ∈ F, ((active F n d).filter (fun z => z.1=i)).card=n i ∧ n i≤d) ∧
    (∀ j ∈ C, witness F n d (price j) ⊆ active F n d ∧ (witness F n d (price j)).card=d) ∧
    (∑ j ∈ C, (1/(d:ℚ))*(∑ z ∈ witness F n d (price j),price j z.1)) ≤ limit := by
  let q := handoff F owner y d o a
  let n := outputCounts C F d q price p (blocks F S owner)
  obtain ⟨inside,cover⟩ := block_cover F S owner maps
  obtain ⟨range,totals,_⟩ := handoff_spec F S owner y d o a maps hy positive bound
  obtain ⟨size,site,wit,cost⟩ := prepared_slots C F d hd q price p (blocks F S owner)
    (block_disjoint F S owner) inside cover range totals w hp sup
  refine ⟨?_,site,wit,cost.trans ((start_sum C F d q price p).le.trans budget)⟩
  have cap := opening_budget F S owner y d hd even o a c γ k maps hy positive bound raw small penalty
  change ((active F n d).card:ℚ) = ∑ i ∈ F,q i at size
  change (1/(d:ℚ))*(∑ i ∈ F,q i) ≤ (k:ℚ)+3/d at cap
  rw [← size] at cap
  have dp : (0:ℚ)<d := by exact_mod_cast hd
  field_simp [dp.ne'] at cap
  change (active F n d).card ≤ k*d+3
  have cap' : ((active F n d).card:ℚ) ≤ k*d+3 := by linarith
  exact_mod_cast cap'

#print axioms prepared_from_activations
end KMeansPreparedGrid
