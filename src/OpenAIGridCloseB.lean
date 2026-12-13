import OpenAIGridManyRun
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansBundleClosing KMeansChordObjective

def widthsB (xs : List ℚ) := xs.map (fun q => if decide (q=(⌊q⌋₊:ℚ)) then (0:ℚ) else 1)
def residueB (xs : List ℚ) := xs.map (fun q => q-(⌊q⌋₊:ℚ))
def totalB (v : List ℚ × List ℚ) : List ℕ :=
  (v.1.zip v.2).map (fun r => ⌊r.1⌋₊ + if decide (r.2=1) then 1 else 0)

abbrev CloseInput := List (List ℕ) × List ℚ × PlanCode
def closeB (v : CloseInput) :=
  totalB (v.2.1,(closeMany v.1 (widthsB v.2.1,residueB v.2.1,v.2.2,[])).2.1)

@[fun_prop] theorem widthsB_poly : Poly widthsB := by
  unfold widthsB; apply Poly.list_map <;> fun_prop
@[fun_prop] theorem residueB_poly : Poly residueB := by
  unfold residueB; apply Poly.list_map <;> fun_prop
@[fun_prop] theorem totalB_poly : Poly totalB := by
  unfold totalB; apply Poly.list_map <;> fun_prop
@[fun_prop] theorem closeB_poly : Poly closeB := by
  have a := Poly.comp many_poly (g:=fun v : CloseInput =>
    (v.1,widthsB v.2.1,residueB v.2.1,v.2.2,([] : List ℕ))) (by fun_prop)
  have out := Poly.comp totalB_poly (g:=fun v : CloseInput =>
    (v.2.1,(closeMany v.1 (widthsB v.2.1,residueB v.2.1,v.2.2,[])).2.1))
    (Poly.pair (by fun_prop) (Poly.comp Poly.fst (Poly.comp Poly.snd a)))
  exact out

theorem totalB_exact {α : Type} (ls : List α) (q y : Point α) :
    totalB (ls.map q,ls.map y) = ls.map (fun i => ⌊q i⌋₊ + if y i = 1 then 1 else 0) := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    simp only [totalB,List.map_cons,List.zip_cons_cons,decide_eq_true_eq] at *
    rw [ih]

theorem closeB_exact {α : Type} [LinearOrder α] (E : Finset α) (ls : List (Finset α))
    (sub : ∀ S ∈ ls,S ⊆ E) (q : Point α) (p : PlanCode) (P : Quadratic α)
    (ok : evaluates E (intervalWidth q) p P) :
    closeB (blockList E ls,E.sort.map q,p) = E.sort.map (roundedCounts P ls q) := by
  have w : widthsB (E.sort.map q) = E.sort.map (intervalWidth q) := by
    simp only [widthsB,List.map_map,Function.comp_def,decide_eq_true_eq]; rfl
  have r : residueB (E.sort.map q) = E.sort.map (remainder q) := by
    rw [residueB,List.map_map]; rfl
  dsimp only [closeB]
  rw [w,r,closeMany_exact E ls sub _ _ p P ok]
  exact totalB_exact _ _ _

#print axioms closeB_poly
#print axioms closeB_exact
end
end KMeansLP.GridEncoding
