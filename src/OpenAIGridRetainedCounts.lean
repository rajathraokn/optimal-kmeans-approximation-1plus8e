import GridPlanSelectors
import OpenAIWindowSettlement
import OpenAIBinaryWordReader
import OAI.Combinatorics.KMedian.Binary.BinaryAutoFiniteLists

namespace KMeansLP.GridRetained
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

/-- Count at index j after allocating an integer budget from left to right. -/
def entry (v : List ℕ × ℕ × ℕ) :=
  min (v.2.1 - ((v.1.take v.2.2).sum)) (v.1[v.2.2]?.getD 0)

@[fun_prop] theorem natSum_poly : Poly (List.sum : List ℕ → ℕ) := by
  have eq : (List.sum : List ℕ → ℕ) = fun xs => ⌊(xs.map (fun n : ℕ => (n : ℚ))).sum⌋₊ := by
    funext xs
    have hc : (xs.map (fun n : ℕ => (n : ℚ))).sum = (xs.sum : ℚ) := by
      induction xs <;> simp_all
    rw [hc,Nat.floor_natCast]
  rw [eq]
  apply Poly.comp Poly.rat_floor
  apply Poly.comp (g:=fun ns : List ℕ => ns.map (fun n : ℕ => (n : ℚ))) Poly.rat_sum
  exact Poly.list_map (as := fun v : List ℕ => v) (f := fun _ (n : ℕ) => (n : ℚ))
    (Poly.comp Poly.rat_ofNat (g:=fun v : List ℕ × ℕ => v.2) (by fun_prop)) Poly.identity

@[fun_prop] theorem entry_poly : Poly entry := by
  have takep : Poly (fun v : List ℕ × ℕ × ℕ => v.1.take v.2.2) :=
    Poly.comp Poly.list_take (g:=fun v : List ℕ × ℕ × ℕ => (v.1,v.2.2)) (by fun_prop)
  have total := Poly.comp natSum_poly takep
  have mn : Poly (fun u : ℕ × ℕ => min u.1 u.2) := by
    simpa only [min_def,decide_eq_true_eq] using
      (Poly.ite (p:=fun u : ℕ × ℕ => decide (u.1 ≤ u.2)) Poly.nat_le
        (f:=fun u => u.1) (g:=fun u => u.2) Poly.fst Poly.snd)
  apply Poly.comp mn (g:=fun v : List ℕ × ℕ × ℕ => (v.2.1-(v.1.take v.2.2).sum,v.1[v.2.2]?.getD 0))
  apply Poly.pair <;> fun_prop (disch := assumption)

def table (v : List ℕ × ℕ) := (List.range v.1.length).map (fun i => entry (v.1,v.2,i))

@[fun_prop] theorem table_poly : Poly table := by
  unfold table
  apply Poly.list_map
  · exact Poly.comp entry_poly (g:=fun v : (List ℕ × ℕ) × ℕ => (v.1.1,v.1.2,v.2)) (by fun_prop)
  · exact Poly.comp Poly.list_indices (g:=fun v : List ℕ × ℕ => v.1) (by fun_prop)

theorem entry_exact {α : Type*} [DecidableEq α] (A : α → ℕ) (xs : List α)
    (nd : xs.Nodup) (n i : ℕ) (hi : i < xs.length) :
    entry (xs.map A,n,i) = keepCounts A xs n xs[i] := by
  induction xs generalizing i n with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨avoid,tail⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => simp [entry,keepCounts]
    | succ i =>
      have lt : i < xs.length := by simpa using hi
      have ne : xs[i] ≠ a := fun e => avoid (e ▸ List.getElem_mem (l:=xs) lt)
      rw [List.getElem_cons_succ,keepCounts,ite_eq_right ne,←ih tail (n-min n (A a)) i lt]
      simp only [entry,List.map_cons,List.take_succ_cons,List.sum_cons,List.getElem?_cons_succ]
      congr 1
      omega

theorem table_exact {α : Type*} [LinearOrder α] (E : Finset α) (A : α → ℕ) (n : ℕ) :
    table (E.sort.map A,n) = E.sort.map (retained E A n) := by
  apply List.ext_getElem
  · simp [table]
  · intro i h1 h2
    have hi : i < E.sort.length := by simpa using h2
    simpa only [table,List.getElem_map,List.getElem_range,retained] using
      entry_exact A E.sort (E.sort_nodup _) n i hi

#print axioms table_exact
#print axioms table_poly
end
end KMeansLP.GridRetained
