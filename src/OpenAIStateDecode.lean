import ClaudeStateWord
namespace KMeansRuntime.StateWord
open KMeansPhysicalCopies
def readStateRow {m n d : ℕ} (word : List Bool) (row : Fin (n+1)) : Finset (Copy (Fin m) d) :=
  Finset.univ.filter fun x => word[ (finProdFinEquiv (row, finProdFinEquiv x)).val ]?.getD false

theorem readStateRow_eq {m n d : ℕ} (u : State (Fin m) (Fin n) d) (row : Fin (n+1)) (x : Copy (Fin m) d) :
    x ∈ readStateRow (stateWord u) row ↔ stateBit u row x = true := by
  let k := finProdFinEquiv (row,finProdFinEquiv x)
  rw [readStateRow,Finset.mem_filter_univ]
  unfold stateWord
  change ((List.ofFn _)[k.val]?.getD false = true) ↔ _
  rw [List.getElem?_ofFn, dite_eq_left k.isLt]
  change (stateBit u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2) = true) ↔ _
  rw [show finProdFinEquiv.symm k = (row,finProdFinEquiv x) from Equiv.symm_apply_apply _ _]
  rw [show finProdFinEquiv.symm (finProdFinEquiv x) = x from Equiv.symm_apply_apply _ _]

def decodeState {m n d : ℕ} (base : State (Fin m) (Fin n) d) (word : List Bool) :
    State (Fin m) (Fin n) d :=
  let active := readStateRow (n:=n) word 0
  let old := fun c : Fin n => readStateRow word c.succ
  if h : d ≤ active.card ∧ ∀ c, old c ⊆ active then ⟨active,old,h.1,h.2⟩ else base

theorem decodeState_word {m n d : ℕ} (base u : State (Fin m) (Fin n) d) :
    decodeState base (stateWord u) = u := by
  have act : readStateRow (stateWord u) (0 : Fin (n+1)) = u.active := by
    ext x
    simpa only [stateBit,Fin.cases_zero,decide_eq_true_eq] using readStateRow_eq u 0 x
  have old (c : Fin n) : readStateRow (stateWord u) c.succ = u.old c := by
    ext x
    simpa only [stateBit,Fin.cases_succ,decide_eq_true_eq] using readStateRow_eq u c.succ x
  simp only [decodeState,act,old,dite_eq_left (And.intro u.mass u.lineage)]

#print axioms decodeState_word
end KMeansRuntime.StateWord
