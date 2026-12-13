import EventBalance

namespace KMeansPhysicalCopies
open KMeansOpeningCount
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} {Δ : ℕ}

theorem chunk_inside (A : Finset (Copy F Δ)) (G : Graph F Δ) (e : Action F Δ) :
    chunk A G e ⊆ A := by
  intro i hi
  cases e with
  | mk h t => cases t with
    | none => exact (Finset.mem_filter.mp hi).1
    | some z => exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1

theorem event_degree (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ)
    (deg : ∀ i ∈ A, (inbound A G i).card=Δ) (i : Copy F Δ) :
    ((unbalanced A G B).filter (fun e => i ∈ chunk A G e)).card ≤ Δ := by
  let U := unbalanced A G B
  by_cases ia : i ∈ A
  · have sub : (U.filter fun e => i ∈ chunk A G e) ⊆
        (inbound A G i).image (fun h => actionFor (heavy A G B) h i) := by
      intro e he
      obtain ⟨u,hit⟩ := Finset.mem_filter.mp he
      obtain ⟨h,hU,emit⟩ := Finset.mem_biUnion.mp u
      have ha := (Finset.mem_sdiff.mp hU).1
      by_cases hv : h ∈ heavy A G B
      · rw [ite_eq_left hv] at emit
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp emit
        obtain ⟨out,sing⟩ := Finset.mem_inter.mp hit
        obtain rfl := Finset.mem_singleton.mp sing
        exact Finset.mem_image.mpr ⟨h,(in_inbound ..).mpr ⟨ha,(Finset.mem_filter.mp hj).2⟩,by simp [actionFor,hv]⟩
      · rw [ite_eq_right hv,Finset.mem_singleton] at emit
        subst e
        exact Finset.mem_image.mpr ⟨h,(in_inbound ..).mpr ⟨ha,(Finset.mem_filter.mp hit).2⟩,by simp [actionFor,hv]⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (deg i ia).le)
  · have emp : (U.filter fun e => i ∈ chunk A G e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun e he => ia (chunk_inside A G e (Finset.mem_filter.mp he).2)
    change (U.filter fun e => i ∈ chunk A G e).card ≤ Δ
    simp [emp]

theorem event_charge_cap (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (dp : 0<Δ)
    (bp : 1≤B) (e : Action F Δ) (u : e ∈ unbalanced A G B) :
    unitCharge e + chunkMass A G e ≤ (B:ℝ)+2 := by
  obtain ⟨h,_,emit⟩ := Finset.mem_biUnion.mp u
  have B1 : (1:ℝ)≤B := by exact_mod_cast bp
  have d1 : (1:ℝ)≤Δ := by exact_mod_cast dp
  have dpos : (0:ℝ)<Δ := by exact_mod_cast dp
  by_cases hv : h ∈ heavy A G B
  · rw [ite_eq_left hv] at emit
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp emit
    have ch : chunk A G (h,some j) = {j} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hj)
    simp only [unitCharge,reduceCtorEq,ite_false,zero_add,chunkMass,ch,Finset.card_singleton,Nat.cast_one]
    exact (one_div_le_one_div_of_le (by norm_num) d1).trans (by linarith)
  · rw [ite_eq_right hv,Finset.mem_singleton] at emit
    subst e
    have ha : h ∈ A := by
      have h' := (Finset.mem_sdiff.mp (show h ∈ A \ balanced A G from by assumption)).1
      exact h'
    have limit : ¬B*(Δ:ℚ)<(outgoing A G h).card := fun large => hv (Finset.mem_filter.mpr ⟨ha,large⟩)
    have mQ : outMass A G h ≤ B := (div_le_iff₀ (by exact_mod_cast dp : (0:ℚ)<Δ)).mpr (le_of_not_gt limit)
    have m : (outMass A G h:ℝ) ≤ B := by exact_mod_cast mQ
    have eq : chunkMass A G (h,none)=(outMass A G h:ℝ) := by simp [chunkMass,chunk,outMass]
    rw [eq]; simp only [unitCharge,ite_true]; linarith

def maskedOut (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (e : Action F Δ) :=
  if e ∈ unbalanced A G B then chunk A G e else ∅

theorem masked_degree [Fintype F] (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ)
    (deg : ∀ i ∈ A, (inbound A G i).card=Δ) (i : Copy F Δ) :
    (Finset.univ.filter (fun e => i ∈ maskedOut A G B e)).card ≤ Δ := by
  have eq : Finset.univ.filter (fun e => i ∈ maskedOut A G B e) =
      (unbalanced A G B).filter (fun e => i ∈ chunk A G e) := by
    ext e
    rw [Finset.mem_filter, Finset.mem_filter]
    by_cases h : e ∈ unbalanced A G B <;> simp [h,maskedOut]
  rw [eq]; exact event_degree A G B deg i

#print axioms event_degree
#print axioms event_charge_cap
end
end KMeansPhysicalCopies
