import SettledCounts
import FractionalStar

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansFrozenStageA KMeansSpecialStar KMeansChordObjective KMeansStageA
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

/-- A summand uses either nominal counts or the activations of one target. -/
structure Marked (κ α : Type*) where
  mark : Option κ
  item : α

def markedBase (c : ℚ) (l : List (Marked κ (ι × ℚ))) : Quadratic ι :=
  ⟨c,l.map Marked.item,[]⟩

def markedValue (c : ℚ) (l : List (Marked κ (ι × ℚ))) (ts : List (Marked κ (Term ι)))
    (y : Option κ → Point ι) :=
  c+(l.map (fun t => t.item.2*y t.mark t.item.1)).sum+
    (ts.map (fun t => t.item.weight*(t.item.shift+affineValue t.item.coeff (y t.mark) t.item.indices)^2)).sum

def markChoice (D : Finset κ) : Option κ → Choice D.card
  | none => .nominal
  | some s => if hs : s ∈ D then .target ((D.orderIsoOfFin rfl).symm ⟨s,hs⟩) else .nominal

def freezeLinear (D : Finset κ) (t : Marked κ (ι × ℚ)) : Linear ι D.card :=
  ⟨t.item.1,t.item.2,markChoice D t.mark⟩

def freezeSquare (D : Finset κ) (t : Marked κ (Term ι)) : Square ι D.card :=
  ⟨t.item,markChoice D t.mark⟩

omit [LinearOrder ι] in
theorem frozen_base (D : Finset κ) (c : ℚ) (l : List (Marked κ (ι × ℚ))) :
    base c (l.map (freezeLinear D))=markedBase c l := by
  simp [base,markedBase,List.map_map,Function.comp_def,freezeLinear]

omit [LinearOrder ι] in
theorem frozen_terms (D : Finset κ) (ts : List (Marked κ (Term ι))) :
    ((ts.map (freezeSquare D)).map Square.term) = ts.map Marked.item := by
  simp [List.map_map,Function.comp_def,freezeSquare]

omit [LinearOrder ι] in
theorem window_rank (D : Finset κ) (W : Finset (Fin D.card)) (s : κ) (hs : s ∈ D) :
    (D.orderIsoOfFin rfl).symm ⟨s,hs⟩ ∈ W ↔ s ∈ labelledWindow D W := by
  let f := D.orderIsoOfFin rfl
  change f.symm ⟨s,hs⟩ ∈ W ↔ s ∈ W.map (D.orderEmbOfFin rfl).toEmbedding
  constructor
  · intro hm
    exact Finset.mem_map.mpr ⟨_,hm,congrArg Subtype.val (f.apply_symm_apply ⟨s,hs⟩)⟩
  · intro hm
    obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp hm
    have e : f i=⟨s,hs⟩ := Subtype.ext eq
    simpa only [← e,OrderIso.symm_apply_apply] using hi

theorem marked_realization (D : Finset κ) [NeZero D.card] (c ξ : ℚ) (e : ι) (u y : Point ι)
    (l : List (Marked κ (ι × ℚ))) (ts : List (Marked κ (Term ι))) (h : Bool) (r : Fin D.card) (k : Bool) :
    markedValue c l ts (fun m => update e u y (indicator ξ (markChoice D m) h r k)) =
      realized e u y ξ c (l.map (freezeLinear D)) (ts.map (freezeSquare D)) h r k := by
  simp only [markedValue,realized,List.map_map,Function.comp_def,freezeLinear,freezeSquare]

omit [LinearOrder ι] [LinearOrder κ] in
/-- At a fully integral point the chord variance vanishes for the entire
marked objective. This includes the case with no target stars. -/
theorem whole_value (c : ℚ) (l : List (Marked κ (ι × ℚ))) (ts : List (Marked κ (Term ι)))
    (u y : Point ι) (ends : ∀ t ∈ ts,∀ i ∈ t.item.indices,y i=0 ∨ y i=u i) :
    markedValue c l ts (fun _ => y)=(aggregate u (markedBase c l) (ts.map Marked.item)).eval y := by
  rw [eval_aggregate]
  have zero (t : Marked κ (Term ι)) (ht : t ∈ ts) : error u t.item.coeff y t.item.indices=0 := by
    unfold error
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rcases ends t ht i hi with a|a <;> simp [a]
  have v : variance u (ts.map Marked.item) y=0 := by
    unfold variance
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    rw [zero p hp,mul_zero]
  simp [v,markedValue,actual,markedBase,Quadratic.eval,List.map_map,Function.comp_def]

#print axioms marked_realization
#print axioms whole_value
end KMeansStarPlan
