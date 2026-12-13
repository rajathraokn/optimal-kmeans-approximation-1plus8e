import GridRun
import FiniteLabels
import PreparedExact
import PreparedFromActivations

namespace KMeansPhysicalCopies
open KMeansHistory KMeansLP KMeansInitialSlots KMeansPreparedGrid KMeansLinkedGrid
open KMeansStarPlan KMeansClipHandoff KMeansStageB KMeansGridHandoff KMeansGridEstimator
open scoped Classical
noncomputable section

/-- Feed the two grid stages into the exact-budget theorem using their chosen
slots and realized charges. Facility labels may be colocated. -/
def gridFromActivations [LinearOrder L] [LinearOrder X] [PseudoMetricSpace X]
    [LinearOrder κ] [DecidableEq R] (C G : Finset X) (labels : Finset L) (S : Finset κ)
    (site : L → X) (fallback : labels) (inside : ∀ i ∈ labels, site i ∈ G) (cn : C.Nonempty)
    (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
    (owner : L → Option κ) (y : Point L) (Δ k : ℕ) (dp : 0<Δ) (even : Even Δ)
    (o : L → ℕ) (a : κ → ℕ) (c : κ → ℚ) (γ : ℚ) (p : X → KMeansStageB.Plan L R)
    (W : Assignment (fun (j:C) (i:G) => d j i) k)
    (h floor : ℚ) (fn : 0≤floor)
    (fb : (C.card:ℚ)*floor ≤ h*dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent)
    (maps : ∀ i ∈ labels,owner i ∈ S.insertNone) (hy : ∀ i ∈ labels,0≤y i)
    (positive : ∀ s ∈ S,0 < mass labels owner y s) (bound : ∀ i ∈ pieces labels owner none,o i≤Δ)
    (raw : rawMass labels S owner Δ o a ≤ k-γ*(∑ s ∈ S,c s)+3/Δ)
    (small : ∀ s ∈ S,(1+γ)*c s ≤ 1/4)
    (penalty : 4*(∑ s ∈ S,((a s:ℚ)/Δ-(1+γ)*c s)^2)≤γ*(∑ s ∈ S,c s))
    (weights : ∀ j ∈ C, weightsValid (p j))
    (sup : ∀ j ∈ C, supplied labels (blocks labels S owner) (1/(Δ:ℚ)) (handoff labels owner y Δ o a)
      (fun i => (d j (site i))^2) (p j))
    (budget : (∑ j ∈ C,startClient labels (1/(Δ:ℚ)) (handoff labels owner y Δ o a)
      (fun i => (d j (site i))^2) (p j))≤(1+h)*∑ j ∈ C,max (fraction d C G k W j) floor) :
    RestrictedGrid labels X d C G k Δ (h:ℝ) := by
  let price := fun j i => (d j (site i))^2
  let n := outputCounts C labels Δ (handoff labels owner y Δ o a) price p (blocks labels S owner)
  obtain ⟨total,_,cells,cost⟩ := prepared_from_activations C labels S owner y Δ k dp even o a c γ price p _
    maps hy positive bound raw small penalty weights (fun _ _ _ _ => sq_nonneg _) sup budget
  have size (j : X) (hj : j ∈ C) := (cells j hj).2
  let U := runOfSlots labels site fallback C cn d n Δ size
  have within (u) (hu : u ∈ U.initial.active) : u.1 ∈ labels :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).1
  let V := U.finiteLabels labels fallback within
  refine ⟨V,rfl,fun i => inside i i.property,?_,W,floor,by exact_mod_cast fn,?_,?_⟩
  · exact (restrict_card labels U.initial.active within).le.trans total
  · change (C.card:ℝ)*(floor:ℝ) ≤ (h:ℝ)*_
    exact_mod_cast fb
  · change (∑ j ∈ C,(U.finiteLabels labels fallback within).initialCost j) ≤ _
    simp_rw [PreparedRun.finite_cost]
    rw [show (∑ j ∈ C,U.initialCost j)=_ from runOfSlots_bill labels site fallback C cn d metric n Δ size]
    have hc := (Rat.cast_le (K:=ℝ)).mpr cost
    simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_max] at hc ⊢
    exact hc

#print axioms gridFromActivations
end
end KMeansPhysicalCopies
