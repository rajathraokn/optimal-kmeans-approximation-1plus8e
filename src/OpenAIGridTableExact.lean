import OpenAIGridEmitExact
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

open KMeansLinkedGrid KMeansStageA KMeansSignedGrid KMeansChordObjective KMeansSpecialStar
open KMeansFrozenStageA KMeansGridPrecision

def finishCounts {α κ : Type} [LinearOrder α] [LinearOrder κ] (E : Finset α)
    (D : α → Finset κ) (q u y : Point α) (c : ℚ) (lin : List (Marked κ (α × ℚ))) (ts : List (Marked κ (Term α))) (de : DecidableEq α) :=
  letI : DecidableEq α := de
  let box := width (weight u) q
  if h : (movable (minusSet E u) box y).Nonempty then
    let e := (movable (minusSet E u) box y).min' h
    if hD : (D e).Nonempty then
      haveI : NeZero (D e).card := ⟨(Finset.card_pos.mpr hD).ne'⟩
      let ξ := y e / weight u e
      let z := settle ξ (frozen ξ c (atoms e box y (lin.map (freezeLinear (D e))) (ts.map (freezeSquare (D e)))))
      specialTable D (integralCount q y) e ⌊q e⌋₊
        (labelledWindow (D e) (window (D e).card (length ξ (D e).card z.1) z.2.1)) z.2.2
    else integralTable D (integralCount q y)
  else integralTable D (integralCount q y)

theorem emit_final {α : Type} [LinearOrder α] {n} (E : Finset α) (S : Finset (Fin n)) (D : α → Finset (Fin n))
    (sub : ∀ i ∈ E,D i ⊆ S) (q s y : Point α) (c : ℚ)
    (l : List (Marked (Fin n) (α × ℚ))) (ts : List (Marked (Fin n) (Term α)))
    (hl : ∀ t ∈ l,t.item.1 ∈ E) (ht : ∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ E) :
    emitRows (records E S D q s y (planCode E c l ts)) = tableCode E D (finishCounts E D q s y c l ts (inferInstance : LinearOrder α).toDecidableEq) := by
  unfold finishCounts
  dsimp only
  split
  next h =>
    split
    next hd => exact emit_special E S D sub q s y c l ts hl ht h hd
    next hd => exact emit_integral E S D sub q s y (planCode E c l ts) (fun _ => hd)
  next h => exact emit_integral E S D sub q s y (planCode E c l ts) (fun a => (h a).elim)

theorem finish_eq_settled {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
    (E : Finset (Id ι κ)) (S : Finset κ) (units : κ → Finset ι) (o : ι → Option κ)
    (q : Point (Id ι κ)) (c : ℚ) (l : List (Marked κ (Id ι κ × ℚ))) (ts : List (Marked κ (Term (Id ι κ)))) :
    let s := signed S units o
    let y := normalizedPlan E s q (markedBase c l) (ts.map Marked.item)
    finishCounts E (targets S units o) q s y c l ts (inferInstance : LinearOrder (Id ι κ)).toDecidableEq =
      settledTable E S units o q c l ts := by
  dsimp only
  let d : DecidableEq (Id ι κ) := fun a b => inferInstanceAs (Decidable (a=b))
  rw [Subsingleton.elim (inferInstance : LinearOrder (Id ι κ)).toDecidableEq d]
  rfl

set_option maxHeartbeats 600000 in
theorem emit_settled {ι : Type} [LinearOrder ι] {n} (F : Finset ι) (S : Finset (Fin n))
    (units : Fin n → Finset ι) (o : ι → Option (Fin n)) (q : Point (Id ι (Fin n)))
    (J : RawObjective (Id ι (Fin n)) (Fin n)) (ok : supported (coordinates F S o) J) :
    let E := coordinates F S o
    let D := targets S units o
    let s := signed S units o
    let β := weight s
    let x := KMeansStageA.start β q
    let c := J.offset q
    let l := J.slopes β
    let ts := J.terms β q
    let v := (E.sort.map (fun i => (q i,s i,width β q i,x i)),planCode E c l ts)
    emitRows (snapshot (groupsOf E S D) v) = tableCode E D (settledTable E S units o q c l ts) := by
  let E := coordinates F S o
  let D := targets S units o
  let s := signed S units o
  let β := weight s
  let c := J.offset q
  let l := J.slopes β
  let ts := J.terms β q
  let y := normalizedPlan E s q (markedBase c l) (ts.map Marked.item)
  have hl : ∀ t ∈ l,t.item.1 ∈ E := by
    simpa only [l,RawObjective.slopes,List.forall_mem_map] using ok.1
  have ht : ∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ E := by
    simp only [ts,RawObjective.terms,List.forall_mem_map,statistic,Finset.mem_sort]
    exact fun t ht _ hi => ok.2 t ht hi
  dsimp only
  rw [snapshot_exact E S D q s J ok,←finish_eq_settled]
  exact emit_final E S D (coordinate_targets F S units o) q s y c l ts hl ht

#print axioms emit_settled
end
end KMeansLP.GridEncoding
