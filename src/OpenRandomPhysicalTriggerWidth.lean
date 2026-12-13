import PivotTransition
import OpenRandomProposalWidth
import OpenRandomTriggerScale
import OpenRandomMixedBranchScale
open private KMeansPhysicalCopies.balancedSet KMeansPhysicalCopies.unbalancedSet
  KMeansPhysicalCopies.probability KMeansPhysicalCopies.balancedSet_eq
  KMeansPhysicalCopies.unbalancedSet_eq KMeansPhysicalCopies.probability_eq from PivotTransition
namespace KMeansPhysicalCopies
open KMeansRounding KMeansSupport
noncomputable section

/-- Common binary width of the realized graph's complete mixed trigger law. -/
theorem random_physical_trigger_width {F : Type*} {Δ : ℕ} [LinearOrder (Copy F Δ)] [LinearOrder (Action F Δ)]
    (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ : ℚ)
    (pn : 0 ≤ p) (hn : 0 ≤ φ) (legal : p*(1+φ) ≤ 1)
    (P H x y : ℕ) (u v : ℤ) (pp : 0 < P) (ph : 0 < H)
    (bp : P ≤ 2^x) (bh : H ≤ 2^y)
    (hp : (u:ℚ) = (P:ℚ)*p) (hh : (v:ℚ) = (H:ℚ)*φ) :
    let law := (pivotBranches A G B p φ pn hn legal).val
    let m := (balanced A G).card
    let n := (unbalanced A G B).card
    let width := fun t : ℕ => t*(x+y+2*((1+t)^4+1)^2)
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(1+width m+width n) ∧
      ∀ a ∈ mixBranches law.1 law.2, ∃ z : ℤ, (z:ℚ) = (D:ℚ)*a.1 := by
  let L := KMeansPhysicalCopies.balancedSet A G
  let R := KMeansPhysicalCopies.unbalancedSet A G B
  let prob := KMeansPhysicalCopies.probability A G p φ
  have p1 : p ≤ 1 := (by nlinarith only [mul_nonneg pn hn] : p ≤ p*(1+φ)).trans legal
  have valid (e : Action F Δ) : 0 ≤ prob e ∧ prob e ≤ 1 := by
    change 0 ≤ KMeansPhysicalCopies.probability A G p φ e ∧ KMeansPhysicalCopies.probability A G p φ e ≤ 1
    rw [KMeansPhysicalCopies.probability_eq]
    unfold triggerProb
    split
    · exact ⟨mul_nonneg pn (by linarith),legal⟩
    · exact ⟨pn,p1⟩
  have cap : P*H ≤ 2^(x+y) := by rw [pow_add]; exact Nat.mul_le_mul bp bh
  have pcap : P ≤ 2^(x+y) := (Nat.le_mul_of_pos_right P ph).trans cap
  obtain ⟨D,lpos,lcap,lw⟩ := KMeansPivot.random_proposal_width L (fun _ => p) 4 (x+y)
    (fun _ _ => ⟨pn,p1⟩) (fun _ _ => ⟨P,pp,pcap,u,hp⟩)
  obtain ⟨E,rpos,rcap,rwgt⟩ := KMeansPivot.random_proposal_width R prob 4 (x+y)
    (fun e _ => valid e) (fun e _ => by
      refine ⟨P*H,Nat.mul_pos pp ph,cap,?_⟩
      change ∃ z : ℤ, (z:ℚ) = ((P*H:ℕ):ℚ)*KMeansPhysicalCopies.probability A G p φ e
      rw [KMeansPhysicalCopies.probability_eq]
      exact random_trigger_scale A G p φ e P H u v hp hh)
  have lset : L = balanced A G := KMeansPhysicalCopies.balancedSet_eq A G
  have rset : R = unbalanced A G B := KMeansPhysicalCopies.unbalancedSet_eq A G B
  rw [lset] at lcap
  rw [rset] at rcap
  refine ⟨2*D*E, Nat.mul_pos (Nat.mul_pos (by decide) lpos) rpos, ?_, ?_⟩
  · dsimp only
    rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 lcap) rcap
  · exact random_mixed_branch_scale _ _ D E lw rwgt

#print axioms random_physical_trigger_width
end
end KMeansPhysicalCopies
