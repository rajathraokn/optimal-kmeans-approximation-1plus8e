import OpenAIGridSelector
import OpenAIGridStepExact
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansSpecialStar KMeansSpecialStar.BinarySettlement KMeansFrozenStageA KMeansChordObjective KMeansLinkedGrid

def linRow (xs : List ℕ) (l : LinCode) : LinearData := (rankMark xs l.1,l.2)
def squareRow (xs : List ℕ) (s : ChordCode) : SquareData :=
  (rankMark xs s.1,(s.2.1,s.2.2.1),s.2.2.2)
abbrev FreezeInput := List ℕ × ℚ × PointData × PlanCode

def windowChoice (v : FreezeInput) :=
  sparseOut ((List.range v.1.length,v.2.1),(v.2.2.2.1,v.2.2.1),
    (v.2.2.2.2.1.map (linRow v.1)),v.2.2.2.2.2.map (squareRow v.1))

@[fun_prop] theorem windowChoice_poly : Poly windowChoice := by
  unfold windowChoice
  apply Poly.comp sparse_poly
  apply Poly.pair
  · exact Poly.pair (Poly.comp Poly.list_indices (g:=fun v : FreezeInput => v.1) Poly.fst) (by fun_prop)
  apply Poly.pair (by fun_prop)
  apply Poly.pair
  · apply Poly.list_map
    · exact Poly.pair (Poly.comp rankMark_poly (g:=fun v : FreezeInput × LinCode => (v.1.1,v.2.1)) (by fun_prop)) (by fun_prop)
    · fun_prop
  · apply Poly.list_map
    · exact Poly.pair (Poly.comp rankMark_poly (g:=fun v : FreezeInput × ChordCode => (v.1.1,v.2.1)) (by fun_prop)) (by fun_prop)
    · fun_prop

variable {α : Type} [LinearOrder α] {n : ℕ}

theorem atom_repr {k} (m : Choice k) (a b c : ℚ) :
    atomData ⟨m,a,b,c⟩ = (selectorData m,a,b,c) := by cases m <;> rfl

theorem frozen_linear (E : Finset α) (D : Finset (Fin n)) (e : α) (he : e ∈ E) (u y : Point α)
    (l : Marked (Fin n) (α × ℚ)) (hl : l.item.1 ∈ E) :
    freezeLin (E.sort.idxOf e,u e,E.sort.map y)
      (linRow (siteList D) (tag l.mark,E.sort.idxOf l.item.1,l.item.2)) =
      atomData (linearAtom e u y (freezeLinear D l)) := by
  have read : readValue (E.sort.map y) (E.sort.idxOf l.item.1) = y l.item.1 := readAt E y _ hl
  by_cases h : l.item.1=e <;>
    simp only [freezeLin,linRow,rankMark_exact,same_position E _ _ hl he,linearAtom,freezeLinear,
      h,ite_true,ite_false,atom_repr,read]

theorem coeff_at (E : Finset α) (e : α) (he : e ∈ E) (a : Point α) (l : List α)
    (hl : ∀ i ∈ l,i ∈ E) :
    coefficient (E.sort.idxOf e) (l.map (fun i => (E.sort.idxOf i,a i))) = amplitude e a l := by
  induction l with
  | nil => simp [amplitude,coefficient]
  | cons i l ih =>
    have hi := hl i (by simp)
    have ht := ih (fun k hk => hl k (by simp [hk]))
    by_cases h : i=e
    · subst i; simp [amplitude,coefficient]
    · have h' := (same_position E i e hi he).not.mpr h
      simpa only [List.map_cons,coefficient,List.filter_cons,decide_eq_false h',Bool.false_eq_true,
        ite_false,amplitude,List.mem_cons,Ne.symm h,false_or] using ht

theorem frozen_square (E : Finset α) (D : Finset (Fin n)) (e : α) (he : e ∈ E) (u y : Point α)
    (s : Marked (Fin n) (Term α)) (hs : ∀ i ∈ s.item.indices,i ∈ E) :
    freezeSq (E.sort.idxOf e,u e,E.sort.map y) (squareRow (siteList D)
      (tag s.mark,s.item.weight,s.item.shift,s.item.indices.map fun i => (E.sort.idxOf i,s.item.coeff i))) =
      atomData (squareAtom e u y (freezeSquare D s)) := by
  have dot_eq : dot (E.sort.map y) (s.item.indices.map fun i => (E.sort.idxOf i,s.item.coeff i)) =
      affineValue s.item.coeff y s.item.indices := by
    simp only [dot,affineValue,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    exact congrArg (s.item.coeff i * ·) (readAt E y i (hs i hi))
  have read : readValue (E.sort.map y) (E.sort.idxOf e) = y e := readAt E y e he
  simp only [freezeSq,squareRow,rankMark_exact,coeff_at E e he _ _ hs,dot_eq,read,
    squareAtom,freezeSquare,atom_repr,pow_two]

#print axioms frozen_linear
#print axioms frozen_square
#print axioms windowChoice_poly
end
end KMeansLP.GridEncoding
