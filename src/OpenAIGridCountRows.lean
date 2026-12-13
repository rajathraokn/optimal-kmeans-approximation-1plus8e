import OpenAIGridSelector
import IssuedPlan
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansSpecialStar KMeansSpecialStar.BinarySettlement KMeansLinkedGrid

/-- Activation counts are stored at the target labels, in ascending order. -/
abbrev CountRow := ℕ × ℕ × List (ℕ × ℕ)
abbrev WindowBits := Bool × ℕ × Bool

def plainRow (xs : List ℕ) (q y : ℚ) : CountRow :=
  let m := ⌊q⌋₊ + if decide (y=0) then 0 else 1
  (m,m,xs.map fun s => (s,m))

def cyclicRow (xs : List ℕ) (q ξ : ℚ) (z : WindowBits) : CountRow :=
  let m := ⌊q⌋₊
  let h := ⌊(xs.length:ℚ)*ξ⌋₊ + if z.1 then 1 else 0
  (m+1,m+if z.2.2 then 1 else 0,xs.map fun s =>
    let k := xs.findIdx (fun t => decide (t=s))
    (s,m+if (xs.length-z.2.1+k)%xs.length < h then 1 else 0))

@[fun_prop] theorem plainRow_poly : Poly (fun v : List ℕ × ℚ × ℚ => plainRow v.1 v.2.1 v.2.2) := by
  dsimp only [plainRow]
  apply Poly.pair (by fun_prop)
  apply Poly.pair (by fun_prop)
  apply Poly.list_map <;> fun_prop

abbrev CycleInput := List ℕ × ℚ × ℚ × WindowBits
@[fun_prop] theorem cyclicRow_poly :
    Poly (fun v : CycleInput => cyclicRow v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  have idx : Poly (fun v : CycleInput × ℕ => v.1.1.findIdx fun t => decide (t=v.2)) := by
    apply Poly.list_findIdx <;> fun_prop
  dsimp only [cyclicRow]
  apply Poly.pair (by fun_prop)
  apply Poly.pair (by fun_prop)
  apply Poly.list_map <;> fun_prop (disch := assumption)

variable {α : Type} {n : ℕ}

def rowAt (D : α → Finset (Fin n)) (a : Counts α (Fin n)) (i : α) : CountRow :=
  (a.opening i,a.nominal i,(D i).sort.map fun s => (s.val,a.activation i s))

theorem plainRow_eq (D : Finset (Fin n)) (q y : ℚ) :
    let m := ⌊q⌋₊+if y=0 then 0 else 1
    plainRow (siteList D) q y = (m,m,D.sort.map (fun s => (s.val,issued D ∅ m s))) := by
  simp only [plainRow,siteList,List.map_map,Function.comp_def,decide_eq_true_eq]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply List.map_congr_left
  intro s hs
  simp [issued,(Finset.mem_sort _).mp hs]

theorem member_window (D : Finset (Fin n)) (s : Fin n) (hs : s ∈ D) (W : Finset (Fin D.card)) :
    s ∈ labelledWindow D W ↔ (enum D).symm ⟨s,hs⟩ ∈ W := by
  rw [labelledWindow,Finset.mem_map]
  constructor
  · rintro ⟨k,hk,h⟩
    have eq : enum D k = ⟨s,hs⟩ := Subtype.ext h
    rwa [←eq,(enum D).symm_apply_apply]
  · intro hm
    exact ⟨_,hm,congrArg Subtype.val ((enum D).apply_symm_apply ⟨s,hs⟩)⟩

theorem cyclicRow_eq (D : Finset (Fin n)) [NeZero D.card] (q ξ : ℚ) (b : Bool) (r : Fin D.card) (z : Bool) :
    let m := ⌊q⌋₊
    let W := labelledWindow D (window D.card (length ξ D.card b) r)
    cyclicRow (siteList D) q ξ (b,r.val,z) =
      (m+1,m+if z then 1 else 0,D.sort.map (fun s => (s.val,issued D W m s))) := by
  have len : (siteList D).length = D.card := by simp [siteList]
  dsimp only [cyclicRow]
  rw [len]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  unfold siteList
  rw [List.map_map]
  apply List.map_congr_left
  intro s hs
  have h := (Finset.mem_sort _).mp hs
  simp only [Function.comp_def,issued,ite_eq_left h,member_window D s h,mem_window_iff]
  rw [←siteList,rank_exact D s h]
  rfl

#print axioms cyclicRow_eq
#print axioms cyclicRow_poly
end
end KMeansLP.GridEncoding
