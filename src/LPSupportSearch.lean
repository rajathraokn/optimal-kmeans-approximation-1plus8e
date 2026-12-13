import LPFeasibilityBox
import PivotCompression
namespace KMeansLP
open KMeansPivot
open scoped BigOperators

/-- An oracle for nonnegative feasibility on a subset of columns suffices to
select a minimal support with one deletion query for each entry of the list. -/
def pruneSupport {C : Type*} [DecidableEq C] (query : Finset C → Bool) : List C → Finset C → Finset C
  | [],S => S
  | j::js,S => pruneSupport query js (if query (S.erase j) then S.erase j else S)

theorem prune_correct {C : Type*} [DecidableEq C] (P : Finset C → Prop)
    (mono : ∀ S T, S ⊆ T → P S → P T) (q : Finset C → Bool) (reflect : ∀ S, q S=true ↔ P S)
    (js : List C) (S : Finset C) (feas : P S) :
    let T := pruneSupport q js S
    T ⊆ S ∧ P T ∧ ∀ j ∈ js, j ∈ T → ¬P (T.erase j) := by
  induction js generalizing S with
  | nil => exact ⟨Finset.Subset.rfl,feas,by simp⟩
  | cons j js ih =>
    simp only [pruneSupport]
    split
    · rename_i yes
      obtain ⟨sub,ok,min⟩ := ih _ ((reflect _).mp yes)
      refine ⟨sub.trans (Finset.erase_subset _ _),ok,?_⟩
      intro i mem h
      rcases List.mem_cons.mp mem with rfl|old
      · exact (Finset.notMem_erase _ _ (sub h)).elim
      · exact min i old h
    · rename_i no
      obtain ⟨sub,ok,min⟩ := ih _ feas
      refine ⟨sub,ok,?_⟩
      intro i mem h
      rcases List.mem_cons.mp mem with rfl|old
      · exact fun dec => no ((reflect _).mpr (mono _ _ (Finset.erase_subset_erase _ sub) dec))
      · exact min i old h

def SupportFeasible {R C : Type*} (ids : List R) (A : R → C → ℚ) (b : R → ℚ) (S : Finset C) : Prop :=
  ∃ w : C → ℚ, (∀ j ∈ S, 0 ≤ w j) ∧ ∀ i ∈ ids, moment S (A i) w = b i

theorem support_mono {R C : Type*} [DecidableEq C] (ids : List R) (A : R → C → ℚ) (b : R → ℚ)
    (S T : Finset C) (st : S ⊆ T) (feas : SupportFeasible ids A b S) : SupportFeasible ids A b T := by
  obtain ⟨w,n,eq⟩ := feas
  let v (i : C) := if i ∈ S then w i else 0
  refine ⟨v,fun j _ => ?_,fun i hi => ?_⟩
  · by_cases h : j ∈ S <;> simp [v,h,n j]
  · change ∑ j ∈ T, A i j*v j = _
    rw [← Finset.sum_subset st (fun j _ h => by simp [v,h])]
    exact (Finset.sum_congr rfl (fun j hj => by simp [v,hj])).trans (eq i hi)

/-- No initial primal solution is supplied as computational data. The oracle
output fixes an independent support, so the subsequent exact linear solve
has unique entries on that support. -/
theorem prune_independent {R C : Type*} [LinearOrder C] (ids : List R) (A : R → C → ℚ)
    (b : R → ℚ) (q : Finset C → Bool) (reflect : ∀ S, q S=true ↔ SupportFeasible ids A b S)
    (S : Finset C) (feas : SupportFeasible ids A b S) :
    let T := pruneSupport q (S.sort (· ≤ ·)) S
    SupportFeasible ids A b T ∧ T ⊆ S ∧ T.card ≤ ids.length ∧ Independent T (ids.map A) := by
  intro T
  obtain ⟨ts,poss,min⟩ := prune_correct _ (support_mono ids A b) q reflect (S.sort (· ≤ ·)) S feas
  obtain ⟨w,nn,eq⟩ := poss
  let out := compress T (ids.map A) w nn
  have feasible : SupportFeasible ids A b out.val.support :=
    ⟨out.val.weight,out.val.nonnegative,fun i hi => (out.val.preserves _ (List.mem_map_of_mem hi)).trans (eq i hi)⟩
  have st : out.val.support = T := by
    apply Finset.Subset.antisymm out.val.subset
    intro j hj
    by_contra absent
    have sub : out.val.support ⊆ T.erase j := fun i hi => Finset.mem_erase.mpr
      ⟨fun h => absent (h ▸ hi),out.val.subset hi⟩
    exact min j (by simpa using ts hj) hj (support_mono ids A b _ _ sub feasible)
  refine ⟨⟨w,nn,eq⟩,ts,?_,?_⟩
  · simpa only [st,List.length_map] using out.property.1
  · simpa only [st] using out.property.2

#print axioms prune_independent
end KMeansLP
