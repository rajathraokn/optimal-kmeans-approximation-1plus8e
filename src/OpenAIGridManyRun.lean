import OpenAIGridManyBound
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansBundleClosing KMeansChordObjective Polynomial

theorem many_budget (xs : List (List ℕ)) (b : BlockData) (pre suf : List (List ℕ)) (eq : xs = pre++suf) :
    (enc (closeMany pre b)).length ≤ prefixBudget.eval (enc (xs,b)).length := by
  let N := (enc (xs,b)).length
  have hn : N = 2*blockBits xs+1+(enc b).length :=
    encodePair_length (encodeList (encodeList Nat.bits)) enc (xs,b)
  have small : (enc b).length ≤ N := by omega
  have len : blockBits pre ≤ N := by
    have h : blockBits xs = blockBits pre+blockBits suf := by
      unfold blockBits
      rw [eq,EncodedList.append,List.length_append]
    omega
  have base := block_length b
  have hu : vectorLength b.1 ≤ N := by omega
  have hx : vectorLength b.2.1 ≤ N := by omega
  let D := vectorDen b.1 * vectorDen b.2.1
  have pos : 0 < D := Nat.mul_pos (vectorDen_pos _) (vectorDen_pos _)
  have low : D ≤ 2^(N+N) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((vectorDen_le _).trans (Nat.pow_le_pow_right (by decide) hu))
      ((vectorDen_le _).trans (Nat.pow_le_pow_right (by decide) hx))
  obtain ⟨eq₁,eq₂,size,hw⟩ := many_bound (D:=D) (H:=N) pre b
    (vector_within _ (dvd_mul_right _ _) hu) (vector_within _ (dvd_mul_left _ _) hx)
  have bound : vectorLength (closeMany pre b).2.1 ≤ N*(30*N+21) := by
    apply (vectorLength_le hw pos low).trans
    rw [size]
    exact Nat.mul_le_mul ((EncodedList.length_le _ _).trans hx) (by omega)
  rw [block_length,eq₁,eq₂]
  simp only [prefixBudget,eval_add,eval_X,eval_mul,eval_C]
  change _ ≤ N + 2*(N*(30*N+21))
  omega

def manyProgram : PolyProgram (enc : List (List ℕ) × BlockData → List Bool) enc (fun v => closeMany v.1 v.2) :=
  closeNext_poly.program.listFold [] prefixBudget many_budget

@[fun_prop] theorem many_poly : Poly (fun v : List (List ℕ) × BlockData => closeMany v.1 v.2) :=
  ⟨manyProgram⟩

variable {α : Type} [LinearOrder α]

def blockList (E : Finset α) (ls : List (Finset α)) :=
  ls.map (fun S => S.sort.map (fun k => E.sort.idxOf k))

theorem closeMany_exact (E : Finset α) (ls : List (Finset α)) (sub : ∀ S ∈ ls,S ⊆ E)
    (u x : Point α) (p : PlanCode) (P : Quadratic α) (ok : evaluates E u p P) :
    closeMany (blockList E ls) (E.sort.map u,E.sort.map x,p,[]) =
      (E.sort.map u,E.sort.map (closeAll P u ls x),p,[]) := by
  induction ls generalizing x with
  | nil => rfl
  | cons S ls ih =>
    have step := blockClose_exact E S (sub S (by simp)) u x p P ok
    unfold blockData at step
    simp only [closeMany,blockList,List.map_cons,List.foldl_cons,closeAll,closeNext,step]
    exact ih (fun s h => sub s (by simp [h])) _

#print axioms manyProgram
#print axioms closeMany_exact
end
end KMeansLP.GridEncoding
