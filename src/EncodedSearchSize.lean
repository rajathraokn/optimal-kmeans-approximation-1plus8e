import BinaryOutput
import PhysicalSearchSize

namespace KMeansHistory
open KMeansBudget KMeansPhysicalCopies
open scoped Classical
noncomputable section

theorem MetricInput.dimension_length (I : MetricInput) : I.n≤I.encode.length := by
  rw [metric_encoding]
  simp only [List.length_append,mask,List.length_ofFn]
  omega

/-- Per restriction, with a split piece for each of the at most |C|+1
intervals at a facility as in LP initialization. -/
theorem MetricInput.history_bound (I : MetricInput) (E : FixedAccuracy ε) (G : Finset (Fin I.n))
    (labels : Finset L) [LinearOrder L] (U : PreparedRun labels (Fin I.n) (2^E.exponent))
    (size : labels.card≤G.card*(I.clients.card+1)) :
    letI : MetricSpace (Fin I.n) := I.space
    let P := U.physicalPlan I.d (fun _ _ => rfl) E.schedule (E.schedule.threshold E.error)
    P.finalLaw.atoms.length ≤ 8^E.schedule.rounds*
      ((I.encode.length*(I.encode.length+1))*(2^E.exponent)+1)^(12*E.schedule.rounds) := by
  letI : MetricSpace (Fin I.n) := I.space
  have cap (A : Finset (Fin I.n)) : A.card≤I.encode.length :=
    (show A.card≤I.n by simpa using Finset.card_le_univ A).trans I.dimension_length
  have count : Fintype.card labels ≤ I.encode.length*(I.encode.length+1) := by
    simpa only [Fintype.card_coe] using size.trans (Nat.mul_le_mul (cap G) (Nat.add_le_add_right (cap I.clients) 1))
  apply (physical_history_size U.initial (U.geometry I.d (fun _ _ => rfl)) E.schedule.clock
    (fun _ u graph => heavyThreshold (E.schedule.threshold E.error) u.active graph) E.schedule.rounds).trans
  gcongr

theorem selection_subset [LinearOrder X] (C G : Finset X) (k : ℕ) (select : Finset X → Finset X)
    (inside : select G ⊆ G) : restrictedSelection C G k select ⊆ G := by
  unfold restrictedSelection
  split
  · exact Finset.Subset.rfl
  · rename_i h
    split
    · rename_i g
      exact (orderedPad_spec G C k g.1 g.2 (le_of_lt (lt_of_not_ge h))).2.1
    · exact inside

/-- Number of outer search words and center candidates for the same
builder and selector as the binary correctness theorem. -/
theorem MetricInput.candidate_bound (I : MetricInput) (E : FixedAccuracy ε) (L : Finset (Fin I.n) → Type*)
    [∀ G,LinearOrder (L G)] (builder : I.GridBuilder E L) :
    letI : MetricSpace (Fin I.n) := I.space
    let c := E.schedule.allowance E.error
    let select := gridChoice I.d (fun _ _ => rfl) I.clients I.facilities I.k L E.schedule E.error builder
    (guesses (I.facilities.sort (· ≤ ·) ×ˢ I.facilities.sort (· ≤ ·)) E.depth).length ≤ (1+I.encode.length^2)^E.depth ∧
    (qRaw I.d I.clients I.facilities (fun G => restrictedSelection I.clients G I.k select) E.depth c).length ≤
      (1+I.encode.length^2)^E.depth*((c+1)*(1+((1+I.encode.length)^E.depth)^2)) := by
  letI : MetricSpace (Fin I.n) := I.space
  let select := gridChoice I.d (fun _ _ => rfl) I.clients I.facilities I.k L E.schedule E.error builder
  have inside (G) : select G ⊆ G := by
    dsimp only [select,gridChoice]
    split
    · rename_i hG
      let P := (builder G hG).run.physicalPlan I.d (fun _ _ => rfl) E.schedule (E.schedule.threshold E.error)
      have sub (eq : DecidableEq (Fin I.n)) := @Plan.selected_subset _ _ eq P I.d I.clients G I.k (E.schedule.allowance E.error)
      exact sub _
    · exact Finset.empty_subset _
  have bound := selection_search_count I.d (fun _ _ => rfl) I.clients I.facilities E.depth
    (E.schedule.allowance E.error) _ (fun G => selection_subset I.clients G I.k select (inside G))
  have cap : I.facilities.card≤I.encode.length :=
    (show I.facilities.card≤I.n by simpa using Finset.card_le_univ I.facilities).trans I.dimension_length
  exact ⟨bound.1.trans (by gcongr), bound.2.trans (by gcongr)⟩

#print axioms MetricInput.history_bound
#print axioms MetricInput.candidate_bound
end
end KMeansHistory
