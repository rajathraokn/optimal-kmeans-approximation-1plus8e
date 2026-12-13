import OpenAIGridPreparationInput
import GridOrdinalGeometry
import OAI.Combinatorics.KMedian.Binary.BinaryAutoExtras
import OAI.Combinatorics.KMedian.Programs.NearestListProgram

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansNearestGrid KMeansNearestPieces GridGeometry MetricSolver QueryInput
open OAI.MetricKMedian Binary Binary.Automatic LPBinary
open scoped BigOperators
noncomputable section

def prices (ds : List ℚ) := ds.map fun q => q*q
def allocationRows (v : Raw) := v.2.1.1.map (fun row => Nearest.filling v.1.2 (prices row))
def unitBill (z : List ℚ × List ℚ) := ((z.1.zip z.2).map (fun p => p.1*p.2)).sum
def unitValues (v : Raw) := ((v.2.1.1.map prices).zip (allocationRows v)).map unitBill
def floored (v : Raw) := (unitValues v).map fun q => max q v.2.2

@[fun_prop] theorem prices_poly : Poly prices := by unfold prices; apply Poly.list_map <;> fun_prop
@[fun_prop] theorem filling_poly : Poly (fun x : List ℚ × List ℚ => Nearest.filling x.1 x.2) :=
  ⟨Nearest.fillingProgram⟩
@[fun_prop] theorem allocationRows_poly : Poly allocationRows := by
  unfold allocationRows
  apply Poly.list_map
  · exact Poly.comp filling_poly (g := fun z : Raw × List ℚ => (z.1.1.2,prices z.2)) (by fun_prop)
  · fun_prop
@[fun_prop] theorem unitBill_poly : Poly unitBill := by
  unfold unitBill
  apply Poly.comp Poly.rat_sum
  apply Poly.list_map <;> fun_prop
@[fun_prop] theorem unitValues_poly : Poly unitValues := by
  have ps : Poly (fun v : Raw => v.2.1.1.map prices) := by apply Poly.list_map <;> fun_prop
  unfold unitValues
  apply Poly.list_map
  · exact Poly.comp unitBill_poly (by fun_prop)
  · exact Poly.comp Poly.list_zip (Poly.pair ps allocationRows_poly)
@[fun_prop] theorem floored_poly : Poly floored := by
  unfold floored
  apply Poly.list_map
  · fun_prop
  · exact unitValues_poly

theorem filling_eq {n : ℕ} (S : Finset (Fin n)) (y p : Fin n → ℚ) (hy : ∀ i ∈ S,0 ≤ y i) :
    Nearest.filling (List.ofFn (fun i => y (enum S i))) (List.ofFn (fun i => p (enum S i))) =
      List.ofFn (fun i => value S y p (enum S i)) := by
  simp only [Nearest.filling,Nearest.entries_ofFn,List.map_ofFn,Function.comp_def,Nearest.amount,
    Nearest.prior_ofFn,allocated_enum S y p hy,Preparation.priorMass,Finset.sum_filter]
  rfl

abbrev Instance.cap (x : Instance) := extendZero x.F (assignment x.I x.F x.eligible).opening
abbrev Instance.price (x : Instance) (c a : Fin x.I.n) := (x.I.d c a)^2
def Instance.values (x : Instance) (c a : Fin x.I.n) := value x.F x.cap (x.price c) a
def Instance.billAt (x : Instance) (c : Fin x.I.n) := unitCost x.F x.cap (x.price c)

theorem submatrix_enum {n : ℕ} (d : Fin n → Fin n → ℚ) (C F : Finset (Fin n)) :
    submatrix d C F = List.ofFn (fun c => List.ofFn (fun a => d (enum C c) (enum F a))) := by
  change (QueryInput.ascending C).map (fun c : C => (QueryInput.ascending F).map (fun a : F => d c a)) = _
  simp only [map_enum]

theorem allocationRows_exact (x : Instance) (h : ℚ) :
    allocationRows (x.view h) = List.ofFn fun c => List.ofFn fun a =>
      x.values (enum x.I.clients c) (enum x.F a) := by
  have cap (i : Fin x.F.card) : x.cap (enum x.F i) = (assignment x.I x.F x.eligible).opening (enum x.F i) := extend_mem _ _ _
  have nonneg (i) (hi : i ∈ x.F) : 0 ≤ x.cap i := by
    change 0 ≤ extendZero _ _ i
    rw [extendZero,dite_eq_left hi]
    exact ((assignment x.I x.F x.eligible).boxed _).1
  simp only [allocationRows,Instance.view,map_enum,submatrix_enum,List.map_ofFn,Function.comp_def,
    prices,←cap]
  apply congrArg List.ofFn
  funext c
  simpa only [Instance.price,Instance.values,pow_two] using filling_eq x.F x.cap (x.price (enum x.I.clients c)) nonneg

theorem unitValues_exact (x : Instance) (h : ℚ) :
    unitValues (x.view h) = List.ofFn fun c => x.billAt (enum x.I.clients c) := by
  rw [unitValues,allocationRows_exact]
  simp only [Instance.view,submatrix_enum,List.map_ofFn,
    Function.comp_def,prices,Gaussian.ListOperation.zip_ofFn]
  apply congrArg List.ofFn
  funext c
  let j := enum x.I.clients c
  have input := opening_data x.I.d x.I.clients x.F x.I.k (assignment x.I x.F x.eligible) ⟨j,j.property⟩
  have hb := cost_enum x.F x.cap (x.price j) (fun a ha => (input.1 a ha).1) input.2.1 (fun _ _ => sq_nonneg _)
  simpa only [unitBill,Gaussian.ListOperation.zip_ofFn,List.map_ofFn,Function.comp_def,List.sum_ofFn,
    Instance.billAt,Instance.price,Instance.values,pow_two,j] using hb.symm

def nearestProgram (h : ℚ) : PolyProgram Instance.word enc (fun x => allocationRows (x.view h)) :=
  (preparationProgram h).comp allocationRows_poly.program

#print axioms nearestProgram
#print axioms allocationRows_exact
#print axioms unitValues_exact
end
end KMeansLP.GridEncoding
