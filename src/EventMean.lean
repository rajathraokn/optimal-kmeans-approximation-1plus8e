import EventIncidence

namespace KMeansPhysicalCopies
open KMeansHistory KMeansCountLaw KMeansOpeningCount
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} [Fintype F] {Δ : ℕ}

omit [Fintype F] in
theorem overlap_mask (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (g : ℝ)
    (e f : Action F Δ) (he : e ∈ unbalanced A G B) (hf : f ∈ unbalanced A G B) :
    overlap g (maskedOut A G B) e f = overlap g (chunk A G) e f := by
  by_cases same : e=f <;> simp [overlap,maskedOut,he,hf,same]

theorem overlap_sum (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (dp : 0<Δ)
    (deg : ∀ i ∈ A, (inbound A G i).card=Δ) :
    let U := unbalanced A G B
    (∑ e ∈ U, ∑ f ∈ U, overlap (1/(Δ:ℝ)) (chunk A G) e f) ≤ 2*(Δ:ℝ)^2*(imbalance A G:ℝ) := by
  let U := unbalanced A G B
  let g : ℝ := 1/Δ
  let out := maskedOut A G B
  have gp : 0≤g := by dsimp [g]; positivity
  have each e (he : e ∈ U) : (∑ f ∈ U, overlap g (chunk A G) e f) ≤ (Δ:ℝ)*chunkMass A G e := by
    have heU : e ∈ unbalanced A G B := he
    have H := incident_sum out Δ g gp (masked_degree A G B deg) e (U.erase e) (by simp)
    have expand : (∑ f ∈ U, overlap g (chunk A G) e f) =
        ∑ f ∈ U.erase e, g*((out e ∩ out f).card:ℝ) := by
      rw [← Finset.sum_erase_add _ _ he]
      simp only [overlap,ite_eq_left rfl,ite_true,add_zero]
      apply Finset.sum_congr rfl
      intro f hf
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hf
      have hfU : f ∈ unbalanced A G B := mem
      simp only [ne.symm,ite_false,out,maskedOut,heU,hfU,ite_true]
    rw [expand]
    have eq : g*((out e).card:ℝ) = chunkMass A G e := by simp [out,maskedOut,heU,chunkMass,g,div_eq_inv_mul]
    rw [eq] at H
    exact H.trans (mul_le_mul_of_nonneg_right (by linarith : (Δ:ℝ)-1 ≤ Δ) (by dsimp [chunkMass]; positivity))
  have whole := Finset.sum_le_sum each
  rw [← Finset.mul_sum,mass_unbalanced A G B dp deg] at whole
  have cnt : ((A \ balanced A G).card:ℝ) ≤ 2*Δ*(imbalance A G:ℝ) := by exact_mod_cast unbalanced_sources A G dp deg
  nlinarith only [whole,mul_le_mul_of_nonneg_left cnt (Nat.cast_nonneg (α:=ℝ) Δ)]

theorem bernoulli_score_mean {E : Type*} [DecidableEq E] (U : Finset E) (p a m : E → ℝ)
    (w : E → E → ℝ) (diag : ∀ e, w e e=0) :
    avg p (score a m w) U.toList ∅ = (∑ e ∈ U, p e*(a e-m e))+
      (1/2:ℝ)*(∑ e ∈ U, ∑ f ∈ U, w e f*(p e*p f)) := by
  have sumAvg (V : Finset E) (f : E → Finset E → ℝ) (xs : List E) (s : Finset E) :
      avg p (fun u => ∑ e ∈ V, f e u) xs s = ∑ e ∈ V, avg p (f e) xs s := by
    induction V using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; simpa using avg_scale p 0 (fun _ => 1) xs s
    | insert e V he ih => simp only [Finset.sum_insert he,avg_plus,ih]
  have expd := avg_congr_on p U (score a m w) (fun s => score a m w (U ∩ s))
    (fun s sub => by simp [Finset.inter_eq_right.mpr sub]) U.toList (fun _ => Finset.mem_toList.mp) ∅ (Finset.empty_subset _)
  rw [expd]
  simp_rw [score_expansion]
  rw [avg_plus,avg_scale,sumAvg,sumAvg]
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    rw [avg_scale,independent_moment _ _ U.nodup_toList]
    simp [he,mul_comm]
  · congr 1
    apply Finset.sum_congr rfl
    intro e he
    rw [sumAvg]
    apply Finset.sum_congr rfl
    intro f hf
    rw [avg_scale,independent_moment _ _ U.nodup_toList]
    by_cases ne : e=f
    · simp [ne,diag]
    · simp [Finset.insert_subset_iff,he,hf,ne]

theorem negative_score (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ : ℚ)
    (dp : 0<Δ) (pp : 0≤p) (hp : 0≤φ) (p1 : φ≤1) (small : 8*p*(Δ:ℚ)^2 ≤ φ)
    (deg : ∀ i ∈ A, (inbound A G i).card=Δ) :
    let g : ℝ := 1/Δ
    let U := unbalanced A G B
    let q := fun e => (triggerProb A G p φ e:ℝ)
    avg q (score unitCharge (chunkMass A G) (overlap g (chunk A G))) U.toList ∅ ≤
      -(p:ℝ)*φ*(imbalance A G:ℝ)/2 := by
  let U := unbalanced A G B
  let g : ℝ := 1/Δ
  let w := overlap g (chunk A G)
  let q := fun e => (triggerProb A G p φ e:ℝ)
  let D := (imbalance A G:ℝ)
  have dn : 0≤D := by dsimp only [D]; exact_mod_cast imbalance_nonneg A G
  have pn : (0:ℝ)≤p := by exact_mod_cast pp
  have bounds e : 0 ≤ q e ∧ q e ≤ 2*(p:ℝ) := by
    dsimp only [q,triggerProb]
    split <;> push_cast <;> constructor
    · exact_mod_cast mul_nonneg pp (show 0≤1+φ by linarith)
    · exact_mod_cast (show p*(1+φ)≤2*p by nlinarith only [mul_le_mul_of_nonneg_left p1 pp])
    · exact pn
    · linarith
  have Wn e f : 0≤w e f := by unfold w overlap g; split <;> positivity
  have pair e f : w e f*(q e*q f) ≤ (2*(p:ℝ))^2*w e f := by
    rw [mul_comm _ (w e f),pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (bounds e).2 (bounds f).2 (bounds f).1 (by positivity)) (Wn e f)
  have both := Finset.sum_le_sum (s:=U) fun e _ => Finset.sum_le_sum (s:=U) fun f _ => pair e f
  simp only [← Finset.mul_sum] at both
  have Z := bernoulli_score_mean U q unitCharge (chunkMass A G) w (fun e => by simp [w,overlap])
  change avg q _ U.toList ∅ ≤ _
  rw [Z]
  have c := signed_linear A G B p φ dp pp hp deg
  have ov := overlap_sum A G B dp deg
  have step : 8*(p:ℝ)*(Δ:ℝ)^2 ≤ (φ:ℝ) := by exact_mod_cast small
  have scale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step pn) dn
  nlinarith only [both,c,mul_le_mul_of_nonneg_left ov (sq_nonneg (2*(p:ℝ))),scale]

#print axioms negative_score
end
end KMeansPhysicalCopies
