import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Exact rational column dependence for support reduction. A row is a rational
function on the ordered column indices. All pivot choices are finite minima. -/
namespace KMeansPivot
open scoped BigOperators
variable {ι : Type*} [LinearOrder ι]

def moment (S : Finset ι) (a w : ι → ℚ) : ℚ := ∑ i ∈ S, a i * w i

/-- Freeze evaluated entries between successive elimination steps. The list lookup
returns zero outside the current support. -/
def table (S : Finset ι) (f : ι → ℚ) : List (ι × ℚ) :=
  (S.sort (· ≤ ·)).map fun i => (i, f i)

def lookup (entries : List (ι × ℚ)) (i : ι) : ℚ := (entries.lookup i).getD 0

theorem lookup_table (S : Finset ι) (f : ι → ℚ) {i : ι} (hi : i ∈ S) :
    lookup (table S f) i = f i := by
  simp only [lookup, table, List.lookup_graph f ((Finset.mem_sort _).mpr hi), Option.getD_some]

theorem table_moment (S : Finset ι) (f w : ι → ℚ) :
    moment S (lookup (table S f)) w = moment S f w :=
  Finset.sum_congr rfl fun i hi => by rw [lookup_table S f hi]

structure Direction (S : Finset ι) (rows : List (ι → ℚ)) where
  coeff : ι → ℚ
  witness : ι
  mem : witness ∈ S
  nonzero : coeff witness ≠ 0
  vanishes : ∀ a ∈ rows, moment S a coeff = 0

def eliminate (a : ι → ℚ) (p : ι) (r : ι → ℚ) (i : ι) : ℚ :=
  r i - (r p / a p) * a i

def extend (S : Finset ι) (a : ι → ℚ) (p : ι) (v : ι → ℚ) (i : ι) : ℚ :=
  if i = p then -moment (S.erase p) a v / a p else v i

theorem extend_moment (S : Finset ι) (a r v : ι → ℚ) (p : ι) (hp : p ∈ S) :
    moment S r (extend S a p v) = moment (S.erase p) (eliminate a p r) v := by
  unfold moment
  rw [← Finset.sum_erase_add _ _ hp]
  have rest : (∑ i ∈ S.erase p, r i * extend S a p v i) = ∑ i ∈ S.erase p, r i * v i :=
    Finset.sum_congr rfl fun i hi => by rw [extend, if_neg (Finset.mem_erase.mp hi).1]
  rw [rest, show extend S a p v p = -moment (S.erase p) a v / a p from if_pos rfl]
  simp only [eliminate, sub_mul, Finset.sum_sub_distrib,
    moment, mul_assoc, ← Finset.mul_sum]
  ring

/-- The selected columns are independent iff a vanishing weighted sum
has zero coefficient at every selected column. -/
def Independent (S : Finset ι) (rows : List (ι → ℚ)) : Prop :=
  ∀ v : ι → ℚ, (∀ a ∈ rows, moment S a v = 0) → ∀ i ∈ S, v i = 0

inductive RankResult (S : Finset ι) (rows : List (ι → ℚ))
  | dependent : Direction S rows → RankResult S rows
  | independent : S.card ≤ rows.length → Independent S rows → RankResult S rows

theorem eliminate_moment (S : Finset ι) (a r w : ι → ℚ) (p : ι) (hp : p ∈ S) (ap : a p ≠ 0) :
    moment (S.erase p) (eliminate a p r) w = moment S r w - r p / a p * moment S a w := by
  have split (b : ι → ℚ) : moment S b w = moment (S.erase p) b w + b p * w p :=
    (Finset.sum_erase_add _ _ hp).symm
  rw [split r, split a]
  unfold moment
  simp only [eliminate, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  field_simp
  ring

/-- Materialize all reduced rows before building their lookup functions.
Keeping this boundary prevents the evaluator from rebuilding a table per lookup. -/
@[noinline] def reducedTables (S : Finset ι) (a : ι → ℚ) (p : ι) (rs : List (ι → ℚ)) :
    List (List (ι × ℚ)) := rs.map fun r => table S (eliminate a p r)

/-- Gaussian row elimination either returns an explicit homogeneous direction
or certifies that the input columns are independent. -/
def classify (rows : List (ι → ℚ)) (S : Finset ι) : RankResult S rows :=
  match rows with
  | [] => if ne : S.Nonempty then
      let x := S.min' ne
      .dependent ⟨fun i => if i = x then 1 else 0, x, Finset.min'_mem _ _, by simp, by simp⟩
    else .independent (by simp [Finset.not_nonempty_iff_eq_empty.mp ne])
      (fun _ _ i hi => (ne ⟨i,hi⟩).elim)
  | a :: rs => by
    let P := S.filter fun i => a i ≠ 0
    by_cases ne : P.Nonempty
    · let p := P.min' ne
      have hp : p ∈ S ∧ a p ≠ 0 := Finset.mem_filter.mp (P.min'_mem ne)
      let T := S.erase p
      let smaller := (reducedTables T a p rs).map lookup
      match classify smaller T with
      | .dependent z =>
        have wi := Finset.mem_erase.mp z.mem
        let coeff := lookup (table S (extend S a p z.coeff))
        refine .dependent ⟨coeff, z.witness, wi.2, ?_, ?_⟩
        · simpa only [coeff, lookup_table S _ wi.2, extend, if_neg wi.1] using z.nonzero
        · intro r hr
          have cached : moment S r coeff = moment S r (extend S a p z.coeff) :=
            Finset.sum_congr rfl fun i hi => by rw [show coeff i = _ from lookup_table S _ hi]
          rw [cached, extend_moment S a r z.coeff p hp.1]
          rcases List.mem_cons.mp hr with rfl | old
          · simp [moment, eliminate, hp.2]
          · rw [← table_moment T (eliminate a p r) z.coeff]
            exact z.vanishes _ (List.mem_map_of_mem (List.mem_map_of_mem (f:=fun r => table T (eliminate a p r)) old))
      | .independent size ind =>
        refine .independent ?_ ?_
        · simp only [T, smaller, reducedTables, Finset.card_erase_of_mem hp.1, List.length_map] at size
          simp only [List.length_cons]
          omega
        · intro w zero
          have za := zero a (List.mem_cons_self ..)
          have part : ∀ i ∈ T, w i = 0 := by
            apply ind w
            intro row hr
            obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
            obtain ⟨r,old,rfl⟩ := List.mem_map.mp hv
            rw [table_moment, eliminate_moment S a r w p hp.1 hp.2, zero r (List.mem_cons_of_mem _ old), za]
            ring
          have other : moment T a w = 0 := Finset.sum_eq_zero fun i hi => by rw [part i hi, mul_zero]
          have pivot : w p = 0 := by
            have cut : moment T a w + a p * w p = moment S a w := Finset.sum_erase_add _ _ hp.1
            rw [other, zero_add, za] at cut
            exact (mul_eq_zero.mp cut).resolve_left hp.2
          intro i hi
          by_cases eq : i = p
          · exact eq ▸ pivot
          · exact part i (Finset.mem_erase.mpr ⟨eq,hi⟩)
    · match classify rs S with
      | .independent size ind =>
        exact .independent (size.trans (Nat.le_succ _))
          (fun w zero => ind w (fun r hr => zero r (List.mem_cons_of_mem _ hr)))
      | .dependent z =>
        refine .dependent ⟨z.coeff, z.witness, z.mem, z.nonzero, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | old
        · apply Finset.sum_eq_zero
          intro i hi
          have h : r i = 0 := by
            by_contra hn
            exact ne ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
          simp [h]
        · exact z.vanishes r old
termination_by rows.length
decreasing_by all_goals simp_all [reducedTables]

#print axioms classify
end KMeansPivot
