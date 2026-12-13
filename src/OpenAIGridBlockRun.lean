import OpenAIGridFoldBound
import OAI.Combinatorics.KMedian.Binary.BinaryListFold
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open Polynomial KMeansLinkedGrid

theorem block_length (b : BlockData) :
    (enc b).length = 2*vectorLength b.1+1+(2*vectorLength b.2.1+1+(enc b.2.2).length) := by
  change (encodePair enc (encodePair enc enc) b).length = _
  rw [encodePair_length,encodePair_length]
  rfl

def prefixBudget : Polynomial ℕ := X + C 2 * (X * (C 30 * X + C 21))

theorem run_fixed (pre : List ℕ) (b : BlockData) :
    (runVector pre b).1 = b.1 ∧ (runVector pre b).2.2 = b.2.2 := by
  induction pre generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih => exact ih (advance b)

theorem prefix_budget (xs : List ℕ) (b : BlockData) (pre suf : List ℕ) (eq : xs = pre++suf) :
    (enc (runVector pre b)).length ≤ prefixBudget.eval (enc (xs,b)).length := by
  let N := (enc (xs,b)).length
  have hn : N = 2*(encodeList Nat.bits xs).length+1+(enc b).length :=
    encodePair_length (encodeList Nat.bits) enc (xs,b)
  have small : (enc b).length ≤ N := by omega
  have len : pre.length ≤ N := by
    have := EncodedList.length_le Nat.bits xs
    have h : xs.length = pre.length+suf.length := by rw [eq,List.length_append]
    omega
  have base := block_length b
  have hu : vectorLength b.1 ≤ N := by omega
  have hx : vectorLength b.2.1 ≤ N := by omega
  have bound := vector_bits pre b N len hu hx
  have fixed := run_fixed pre b
  rw [block_length,fixed.1,fixed.2]
  simp only [prefixBudget,eval_add,eval_X,eval_mul,eval_C]
  change _ ≤ N + 2*(N*(30*N+21))
  omega

def advanceProgram : PolyProgram (enc : BlockData × ℕ → List Bool) enc (fun v => advance v.1) :=
  (Poly.comp advance_poly (g:=fun v : BlockData × ℕ => v.1) Poly.fst).program

def runProgram : PolyProgram (enc : List ℕ × BlockData → List Bool) enc (fun v => runVector v.1 v.2) :=
  advanceProgram.listFold 0 prefixBudget prefix_budget

@[fun_prop] theorem runVector_poly : Poly (fun v : List ℕ × BlockData => runVector v.1 v.2) :=
  ⟨runProgram⟩

def blockRun (b : BlockData) := runVector b.2.2.2 b
def blockOpen (b : BlockData) := (blockRun b).2.1
def blockClose (b : BlockData) := pickStep true (blockRun b)

@[fun_prop] theorem blockRun_poly : Poly blockRun :=
  Poly.comp runVector_poly (g:=fun b : BlockData => (b.2.2.2,b)) (by fun_prop)
@[fun_prop] theorem blockOpen_poly : Poly blockOpen := by unfold blockOpen; fun_prop
@[fun_prop] theorem blockClose_poly : Poly blockClose := Poly.comp (pickStep_poly true) (g:=blockRun) blockRun_poly

variable {α : Type} [LinearOrder α]

theorem blockRun_exact (E S : Finset α) (sub : S ⊆ E) (u x : Point α) (p : PlanCode) (P : Quadratic α)
    (ok : evaluates E u p P) :
    blockRun (blockData E S u x p) = blockData E S u (openBlock P S u x) p := by
  rw [blockRun,runVector,fold_exact E S sub u x p P ok]
  have len : (blockData E S u x p).2.2.2.length = S.card := by simp [blockData]
  rw [len]
  rfl

theorem blockOpen_exact (E S : Finset α) (sub : S ⊆ E) (u x : Point α) (p : PlanCode) (P : Quadratic α)
    (ok : evaluates E u p P) :
    blockOpen (blockData E S u x p) = E.sort.map (openBlock P S u x) := by
  rw [blockOpen,blockRun_exact E S sub u x p P ok]
  rfl

theorem blockClose_exact (E S : Finset α) (sub : S ⊆ E) (u x : Point α) (p : PlanCode) (P : Quadratic α)
    (ok : evaluates E u p P) :
    blockClose (blockData E S u x p) = E.sort.map (closeBlock P S u x) := by
  rw [blockClose,blockRun_exact E S sub u x p P ok,pick_axis E S sub u _ p P ok]
  rfl

#print axioms runProgram
#print axioms blockClose_exact
end
end KMeansLP.GridEncoding
