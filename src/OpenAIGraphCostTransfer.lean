import GraphGeneratorMoments
import OpenAIHistorySurvival

namespace KMeansPhysicalCopies.GeneratedHistory
open KMeansHistory KMeansRounding KMeansSupport KMeansPhysicalGenerator
open OAI.MetricKMedian.RationalPhysicalKernel (enumeration copyOrder)
open scoped Classical
noncomputable section
variable {m d : ℕ} {C : Type}
local instance : LinearOrder (Copy (Fin m) d) := copyOrder

def graphDistribution (S : State (Fin m) C d) (geom : Geometry (Fin m)) (clock : Clock d) :=
  asHistory (graph geom clock S) (openAIGraphLaw_spec S.active geom clock S.mass (enumeration S.active)).1

private def original (S : State (Fin m) C d) (geom : Geometry (Fin m)) (clock : Clock d) :=
  asHistory (graphLaw S geom clock) (graphOK S geom clock).1

private theorem matching_hits (S : State (Fin m) C d) (geom : Geometry (Fin m)) (clock : Clock d) :
    let A := S.active
    let eq := fun H : Graph (Fin m) d =>
      mean (graph geom clock S) (hit H) = mean (graphLaw S geom clock) (hit H)
    (∀ i ∈ A, ∀ h ∈ A, eq {(i,h)}) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ h ∈ A, eq {(i,h),(j,h)} := by
  let fresh := openAIGraphLaw_spec S.active geom clock S.mass (enumeration S.active)
  let prev := graph_probs S geom clock
  have node (i : Copy (Fin m) d) : (pivotNode S.active geom clock i).2 =
      (nodeData S.active geom clock.τ i).2 := by
    exact congrArg (fun o : LinearOrder (Copy (Fin m) d) =>
      (@clippedNode (Fin m) d inferInstance o S.active geom clock.τ i).2) (GraphFromState.order_eq m d)
  constructor
  · intro i hi h hh
    exact ((fresh.2.2.2.1 i hi h hh).trans (congrFun (node i) h)).trans (prev.1 i hi h hh).symm
  · intro i hi j hj ne h hh
    have pr := fresh.2.2.2.2 i hi j hj ne h hh h hh
    have old := prev.2 i hi j hj ne h hh h hh
    apply (pr.trans (congrArg₂ (·*·) (congrFun (node i) h) (congrFun (node j) h))).trans
    convert old.symm using 3
    all_goals first | rfl | (ext e; simp)

private theorem hit_mean (S : State (Fin m) C d) (geom : Geometry (Fin m)) (clock : Clock d)
    (H : Graph (Fin m) d) (h : mean (graph geom clock S) (hit H) = mean (graphLaw S geom clock) (hit H)) :
    SameMean (graphDistribution S geom clock) (original S geom clock) (fun G => (hit H G : ℝ)) := by
  unfold SameMean graphDistribution original
  exact (cast_mean _ _ (hit H)).trans ((congrArg (fun q : ℚ => (q:ℝ)) h).trans (cast_mean _ _ (hit H)).symm)

private theorem diff_mem {α : Type*} {inst : DecidableEq α} (A I : Finset α)
    (h : ↥(@SDiff.sdiff _ (@Finset.instSDiff α inst) A I)) : h.val ∈ A :=
  @Finset.sdiff_subset _ inst _ _ _ h.property

/-- Every expected graph generator may be transferred, for arbitrary prices,
even though the original pivot law and OpenAI law have different atom lists. -/
theorem graph_generator_eq (S : State (Fin m) C d) (geom : Geometry (Fin m)) (clock : Clock d)
    (I : Finset (Copy (Fin m) d)) (live : I ⊆ S.active) (price : Fin m → ℝ) (g t B b : ℝ) :
    SameMean (graphDistribution S geom clock) (asHistory (graphLaw S geom clock) (graphOK S geom clock).1)
      (fun G => fullGenerator S.active I G price g t B b) := by
  let L := graphDistribution S geom clock
  let M := original S geom clock
  let equal := matching_hits S geom clock
  have one (i h : Copy (Fin m) d) (hi : i ∈ S.active) (hh : h ∈ S.active) :
      SameMean L M (fun G => edgeBit S.active G i h) := by
    simp_rw [edge_hit _ _ i h hi]
    exact hit_mean S geom clock _ (equal.1 i hi h hh)
  have two (i j h : Copy (Fin m) d) (hi : i ∈ S.active) (hj : j ∈ S.active) (hh : h ∈ S.active) :
      SameMean L M (fun G => edgeBit S.active G i h * edgeBit S.active G j h) := by
    by_cases eq : i = j
    · subst j
      have square (G : Graph (Fin m) d) : edgeBit S.active G i h * edgeBit S.active G i h = edgeBit S.active G i h := by
        unfold edgeBit; split <;> simp
      simp_rw [square]
      exact one i h hi hh
    · have product (G : Graph (Fin m) d) : edgeBit S.active G i h * edgeBit S.active G j h =
          (hit {(i,h),(j,h)} G : ℝ) := by
        rw [edge_hit _ _ i h hi,edge_hit _ _ j h hj]
        by_cases a : (i,h) ∈ G <;> by_cases b : (j,h) ∈ G <;> simp [hit,Finset.insert_subset_iff,a,b]
      simp_rw [product]
      exact hit_mean S geom clock _ (equal.2 i hi j hj eq h hh)
  simp_rw [fullGenerator_eq _ _ _ _ _ _ _ _ live]
  exact SameMean.atGraph_eq _ _ _ _ _ _ _ _ _ _
    (fun i j => one i.1 j.1 (live i.2) (live j.2))
    (fun i h => one i.1 h.1 (live i.2) (diff_mem _ _ h))
    (fun i j h => two i.1 j.1 h.1 (live i.2) (live j.2) (diff_mem _ _ h))

#print axioms graph_generator_eq
end
end KMeansPhysicalCopies.GeneratedHistory
