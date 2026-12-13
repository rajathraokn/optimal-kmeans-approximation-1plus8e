import GridPlanSelectors
import OpenAIWindowSettlement
import OpenAIBinaryWordReader
import OAI.Combinatorics.KMedian.Binary.BinaryAutoFiniteLists

namespace KMeansLP.GridRetained
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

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

end
end KMeansLP.GridRetained
