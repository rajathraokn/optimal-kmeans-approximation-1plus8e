import OpenAIGridActive
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid

def advance (b : BlockData) : BlockData := (b.1,pickStep false b,b.2.2)
@[fun_prop] theorem advance_poly : Poly advance :=
  by unfold advance; fun_prop

variable {α : Type} [LinearOrder α]

def pivot (P : Quadratic α) (S : Finset α) (u x : Point α) : Point α :=
  match choosePair (movable S u x) with
  | none => x
  | some (i,j) => pairMove P u x i j

theorem pick_pair (E S : Finset α) (sub : S ⊆ E) (u x : Point α) (p : PlanCode) (P : Quadratic α)
    (ok : evaluates E u p P) :
    pickStep false (blockData E S u x p) = E.sort.map (pivot P S u x) := by
  let F := movable S u x
  have inside : F ⊆ E := (Finset.filter_subset _ _).trans sub
  unfold pickStep pivot
  rw [active_exact E S sub]
  by_cases h : (movable S u x).Nonempty
  · rw [sorted_min F h]
    let i := F.min' h
    let G := F.erase i
    by_cases h' : ((movable S u x).erase ((movable S u x).min' h)).Nonempty
    · rw [sorted_min G h']
      have hi := inside (F.min'_mem h)
      have hj := inside (Finset.mem_erase.mp (G.min'_mem h')).2
      simp only [choosePair,dite_eq_left h,dite_eq_left h']
      simp
      exact pairMove_exact E u x p P ok i (G.min' h') hi hj
    · have eq := Finset.not_nonempty_iff_eq_empty.mp h'
      simp only [choosePair,dite_eq_left h,dite_eq_right h']
      rw [eq]
      simp [blockData]
  · have eq := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [choosePair,dite_eq_right h]
    rw [eq]
    simp [blockData]

theorem pick_axis (E S : Finset α) (sub : S ⊆ E) (u x : Point α) (p : PlanCode) (P : Quadratic α)
    (ok : evaluates E u p P) :
    pickStep true (blockData E S u x p) = E.sort.map (finish P S u x) := by
  unfold pickStep finish
  rw [active_exact E S sub]
  by_cases h : (movable S u x).Nonempty
  · rw [sorted_min _ h,dite_eq_left h]
    have hi := sub (Finset.mem_filter.mp ((movable S u x).min'_mem h)).1
    simp
    exact axisMove_exact E u x p P ok _ hi _
  · rw [dite_eq_right h,Finset.not_nonempty_iff_eq_empty.mp h]
    simp [blockData]

theorem run_pivot (P : Quadratic α) (S : Finset α) (u x : Point α) (n : ℕ) :
    KMeansLinkedGrid.run P S u (n+1) x = KMeansLinkedGrid.run P S u n (pivot P S u x) := by
  rw [KMeansLinkedGrid.run,pivot]
  cases h : choosePair (movable S u x) with
  | none =>
    cases n with
    | zero => rfl
    | succ n => rw [KMeansLinkedGrid.run,h]
  | some ij => rfl

theorem fold_exact (E S : Finset α) (sub : S ⊆ E) (u x : Point α) (p : PlanCode) (P : Quadratic α)
    (ok : evaluates E u p P) (l : List ℕ) :
    l.foldl (fun b _ => advance b) (blockData E S u x p) =
      blockData E S u (KMeansLinkedGrid.run P S u l.length x) p := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons,List.length_cons,run_pivot]
    have eq : advance (blockData E S u x p) = blockData E S u (pivot P S u x) p := by
      rw [advance,pick_pair E S sub u x p P ok]
      rfl
    rw [eq,ih]

#print axioms fold_exact
#print axioms pick_axis
end
end KMeansLP.GridEncoding
