import PhysicalSelection
import SearchSize

namespace KMeansHistory

theorem bind_size (L : Law A) (step : A → Law B) (n : ℕ)
    (bound : ∀ a ∈ states L,(step a).atoms.length≤n) :
    (bind L step).atoms.length≤L.atoms.length*n := by
  have cmp := length_flatMap_bound (states L) (fun u => states (step u)) n
    (by simpa only [states,List.length_map] using bound)
  rw [← states_bind] at cmp
  simpa only [states,List.length_map] using cmp

end KMeansHistory

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped Classical
noncomputable section

def graphCount (n : ℕ) := (1+n*n)^2+1
def actionsCount (n : ℕ) := 2*((1+n*(n+1))^4+1)

theorem graph_size [SamplingOrder F] [Fintype F] (s : State F X Δ) (geom : Geometry F) (clock : Clock Δ) :
    (graphLaw s geom clock).length≤graphCount (Fintype.card F*Δ) := by
  have size := (orderedGraph_spec s.active geom clock s.mass).2.1
  have cap : s.active.card≤Fintype.card F*Δ := by simpa [Copy] using Finset.card_le_univ s.active
  apply size.trans
  unfold graphCount
  gcongr

theorem action_size [SamplingOrder F] [Fintype F] (A : Finset (Copy F Δ)) (G : Graph F Δ) (clock : Clock Δ)
    (good : admissible A G) :
    (actionLaw A G clock good).atoms.length ≤ actionsCount (Fintype.card F*Δ) := by
  let z := orderedBranches A G clock
  let n := Fintype.card F*Δ
  have bc : (balanced A G).card≤n := by simpa [n,Copy] using Finset.card_le_univ (balanced A G)
  have uc : (unbalanced A G clock.B).card≤n*(n+1) := by
    simpa [n,Action,Copy] using Finset.card_le_univ (unbalanced A G clock.B)
  have bmax : n≤n*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
  have bal : z.val.1.length≤(1+n*(n+1))^4+1 :=
    z.property.2.2.1.trans (by gcongr; exact bc.trans bmax)
  have unb : z.val.2.length≤(1+n*(n+1))^4+1 :=
    z.property.2.2.2.1.trans (by gcongr)
  change (mixBranches z.val.1 z.val.2).length ≤ 2*((1+n*(n+1))^4+1)
  simp only [mixBranches,List.length_append,List.length_map]
  omega

theorem branch_size [SamplingOrder F] [Fintype F] (s : State F X Δ) (G : Graph F Δ) (clock : Clock Δ) :
    (branchStep s G clock).atoms.length ≤ actionsCount (Fintype.card F*Δ) := by
  unfold branchStep
  split
  next ok =>
    apply (bind_size _ _ 1 (by intro w _; exact Nat.le_refl 1)).trans
    rw [Nat.mul_one]
    exact action_size _ _ _ ok
  next =>
    change 1≤2*((1+_)^4+1)
    omega

theorem branch_polynomial (n : ℕ) : graphCount n*actionsCount n≤8*(n+1)^12 := by
  have small : 1+n*n≤(n+1)^2 := by nlinarith
  have big : 1+n*(n+1)≤(n+1)^2 := by nlinarith
  have g : (1+n*n)^2≤(n+1)^4 := (Nat.pow_le_pow_left small 2).trans_eq (by ring)
  have a : (1+n*(n+1))^4≤(n+1)^8 := (Nat.pow_le_pow_left big 4).trans_eq (by ring)
  have g1 : 1≤(n+1)^4 := Nat.one_le_pow _ _ (by omega)
  have a1 : 1≤(n+1)^8 := Nat.one_le_pow _ _ (by omega)
  have gb : graphCount n≤2*(n+1)^4 := by unfold graphCount; omega
  have ab : actionsCount n≤4*(n+1)^8 := by unfold actionsCount; omega
  exact (Nat.mul_le_mul gb ab).trans_eq (by ring)

theorem physical_history_size [SamplingOrder F] [Fintype F] (s : State F X Δ) (geom : Geometry F) (clock : ℕ → Clock Δ)
    (thresh : ℕ → State F X Δ → Graph F Δ → ℚ) (T : ℕ) :
    let n := Fintype.card F*Δ
    (run s (fun r => adaptiveStep geom (clock r) (thresh r)) T).atoms.length ≤
      8^T*(n+1)^(12*T) := by
  apply run_size
  intro r _ a _
  let u := a.2
  unfold adaptiveStep
  exact (bind_size _ _ _ (fun G _ => branch_size u G _)).trans
    ((Nat.mul_le_mul_right _ (graph_size u geom (clock r))).trans (branch_polynomial _))

#print axioms physical_history_size
end
end KMeansPhysicalCopies
