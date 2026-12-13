import CountBounds

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansFrozenStageA KMeansSpecialStar KMeansChordObjective KMeansStageA KMeansSignedGrid
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
local notation "I" => Id ι κ

/-- GP.15–17 and the count discrepancy use one table of natural
activations, physical openings and nominal counts, including the case
where no coordinate is fractional. -/
theorem joint_settlement (E : Finset I) (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (q : Point I) (c : ℚ) (lin : List (Marked κ (I × ℚ))) (ts : List (Marked κ (Term I)))
    (nn : ∀ i ∈ E,0≤q i) (sub : ∀ e ∈ E,targets S unit owner e ⊆ S)
    (lsub : ∀ t ∈ lin,t.item.1 ∈ E) (ssub : ∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ E)
    (valid : ∀ t ∈ ts,0≤t.item.weight ∧ t.item.indices.Nodup ∧
      ∀ i ∈ t.item.indices,∀ j ∈ t.item.indices,0≤t.item.coeff i*t.item.coeff j) :
    let D := targets S unit owner
    let u := signed S unit owner
    let β := weight u
    let b := markedBase c lin
    let terms := ts.map Marked.item
    let X := planned E u q b terms
    ∃ n : Counts I κ, n.valid E D q ∧
      markedValue c lin ts (n.coordinate D β q) ≤ (aggregate (width β q) b terms).eval (start β q) ∧
      ((∀ i ∈ E,netCount S n.opening n.activation i=u i*X i) ∨ ∃ e ∈ E,
        netCount S n.opening n.activation e-u e*X e<2 ∧
        ∀ i ∈ E,i≠e → netCount S n.opening n.activation i=u i*X i) := by
  let D := targets S unit owner
  let u := signed S unit owner
  let β := weight u
  let box := width β q
  let b := markedBase c lin
  let terms := ts.map Marked.item
  let y := normalizedPlan E u q b terms
  let X := planned E u q b terms
  let a := integralCount q y
  have pos (i : I) := weight_pos u i
  have bok (A : Finset I) (_ : A ∈ [plusSet E u,freeSet E u,minusSet E u]) : b.admissible A := by
    intro i j w mem
    exact False.elim (List.not_mem_nil mem)
  have ok (t : Term I) (ht : t ∈ terms) : 0≤t.weight ∧ t.indices.Nodup ∧
      ∀ i ∈ t.indices,∀ j ∈ t.indices,0≤t.coeff i*t.coeff j := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact valid p hp
  obtain ⟨down,cases⟩ := classify_plan E u q b terms nn bok ok
  have whole (i : I) (hi : i ∈ E) (endpt : y i=0 ∨ y i=box i) :
      flag i*(a i:ℚ)-(∑ s ∈ S,(issued (D i) ∅ (a i) s:ℚ))=u i*X i := by
    rw [whole_net S unit owner i (a i) (sub i hi)]
    exact congrArg (u i*·) (integral_value β q y i (pos i) endpt)
  rcases cases with all|⟨e,he,ξ,lo,hi,frac,xfrac,fixed⟩
  · let n := integralTable D a
    refine ⟨n,integral_valid E D a q (fun i hi => integral_cap β q y i (nn i hi) (all i hi)),?_,Or.inl (fun i hi => whole i hi (all i hi))⟩
    calc
      _ = markedValue c lin ts (fun _ => y) :=
        marked_congr E c lin ts _ _ lsub ssub (fun m i hi => integral_coordinate D β q y (pos i) (all i hi) m)
      _ = _ := whole_value c lin ts box y (fun t ht i h => all i (ssub t ht i h))
      _ ≤ _ := down
  · obtain ⟨heE,sign⟩ := Finset.mem_filter.mp he
    have nonempty : (D e).Nonempty := by
      by_contra empty
      have z := Finset.not_nonempty_iff_eq_empty.mp empty
      change flag e-((D e).card:ℚ)<0 at sign
      rw [z] at sign
      have f : 0≤flag e := by cases e <;> norm_num [flag]
      simp at sign
      linarith
    letI : NeZero (D e).card := ⟨(Finset.card_pos.mpr nonempty).ne'⟩
    let linear := lin.map (freezeLinear (D e))
    let squares := ts.map (freezeSquare (D e))
    let m := ⌊q e⌋₊
    let z := settle ξ (frozen ξ c (atoms e box y linear squares))
    let W := labelledWindow (D e) (window (D e).card (length ξ (D e).card z.1) z.2.1)
    let n := specialTable D a e m W z.2.2
    have nd (s) (hs : s ∈ squares) : s.term.indices.Nodup := by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      exact (valid t ht).2.1
    have ends (s) (hs : s ∈ squares) (i) (mem : i ∈ s.term.indices) (ne : i≠e) : y i=0 ∨ y i=box i := by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      exact fixed i (ssub t ht i mem) ne
    obtain ⟨cost,gap⟩ := settle_counts S unit owner e (sub e heE) box y m ξ c lo hi linear squares frac nd ends
    have specialWidth : box e=β e := by
      have rawEq : (m:ℚ)+y e/β e=(m:ℚ)+ξ := xfrac
      have ratio := add_left_cancel rawEq
      have beta : y e=ξ*β e := (div_eq_iff (pos e).ne').mp ratio
      change y e=box e*ξ at frac
      exact (mul_right_cancel₀ lo.ne' (frac.symm.trans (beta.trans (mul_comm ..))))
    have nonint (h : q e=(m:ℚ)) : False := by
      have zero : box e=0 := by
        change β e*(if q e=↑⌊q e⌋₊ then 0 else 1)=0
        rw [if_pos h,mul_zero]
      exact (pos e).ne' (specialWidth.symm.trans zero)
    let eval := fun (de : DecidableEq I) => @realized I de (D e).card _ e box y ξ c linear squares z.1 z.2.1 z.2.2
    have independence (de fd : DecidableEq I) : eval de=eval fd := congrArg eval (Subsingleton.elim de fd)
    refine ⟨n,special_valid E D a q e m W _ (labelledWindow_subset (D e) _)
      (upper_endpoint (q e) (nn e heE) nonint) (fun i h neq => integral_cap β q y i (nn i h) (fixed i h neq)),?_,Or.inr ⟨e,heE,?_,?_⟩⟩
    · calc
        _ = markedValue c lin ts (fun mark => @update I (inferInstance : LinearOrder I).toDecidableEq e box y (indicator ξ (markChoice (D e) mark) z.1 z.2.1 z.2.2)) :=
          marked_congr E c lin ts _ _ lsub ssub (fun mark i h => special_coordinate D e β q y pos ξ z.1 z.2.1 z.2.2
            mark i (fixed i h) specialWidth)
        _ = _ := marked_realization (D e) c ξ e box y lin ts z.1 z.2.1 z.2.2
        _ ≤ _ := (independence _ _).le.trans cost
        _ ≤ _ := by
          change (aggregate box (base c (lin.map (freezeLinear (D e)))) ((ts.map (freezeSquare (D e))).map Square.term)).eval y ≤ _
          rw [frozen_base,frozen_terms]
          exact down
    · change flag e*(n.opening e:ℚ)-(∑ s ∈ S,(n.activation e s:ℚ))-u e*X e<2
      change X e=(m:ℚ)+ξ at xfrac
      simp only [n,specialTable,↓reduceIte,xfrac]; exact gap
    · intro i h ne
      change flag i*(n.opening i:ℚ)-(∑ s ∈ S,(n.activation i s:ℚ))=u i*X i
      simpa only [n,specialTable,if_neg ne] using whole i h (fixed i h ne)

#print axioms joint_settlement
end KMeansStarPlan
