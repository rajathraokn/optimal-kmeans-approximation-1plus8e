import PhysicalRows

namespace KMeansPhysicalCopies
open KMeansFCI KMeansPhysicalGenerator
open scoped BigOperators Classical
noncomputable section

theorem uniform_average {T : Type*} (I : Finset T) (g y : ℝ) (hy : 0<y) (f : T → ℝ) :
    y*avg (fun _ : I => g/y) (fun i => f i.1) = sumRow I g f := by
  unfold avg
  rw [Finset.mul_sum]
  change (∑ i : I, y*(g/y*f i.1))=_
  calc
    _ = ∑ i : I, g*f i.1 := Finset.sum_congr rfl fun i _ => by field_simp
    _ = _ := Finset.sum_attach I (fun i => g*f i)

theorem normalized_data {T : Type*} (I : Finset T) (g : ℝ) (d : T → ℝ) (hg : 0 < g)
    (Vpos : 0 < oldCost g (fun i => (d i)^2) I) :
    let V := oldCost g (fun i => (d i)^2) I
    let y := oldMass g I
    let σ := Real.sqrt (V/y)
    0 < y ∧ 0 < σ ∧ y*σ^2=V ∧ (∑ _i : I, g/y)=1 ∧
      avg (fun _ : I => g/y) (fun i => (d i.1/σ)^2)=1 := by
  let V := oldCost g (fun i => (d i)^2) I
  let y := oldMass g I
  let σ := Real.sqrt (V/y)
  have size : 0 < I.card := by
    by_contra! h
    have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [empty,oldCost] at Vpos
  have y0 : 0 < y := mul_pos hg (by exact_mod_cast size)
  have σ0 : 0 < σ := Real.sqrt_pos.mpr (div_pos Vpos y0)
  have σeq : σ^2=V/y := Real.sq_sqrt (div_pos Vpos y0).le
  have form : y*σ^2=V := by rw [σeq]; field_simp
  have mass : (∑ _i : I, g/y)=1 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,y,oldMass]
    have sz : (I.card:ℝ)≠0 := by exact_mod_cast size.ne'
    field_simp [hg.ne',sz]
  refine ⟨y0,σ0,form,mass,?_⟩
  have sc := uniform_average I g y y0 (fun i => (d i/σ)^2)
  change y*avg (fun _ : I => g/y) (fun i => (d i.1/σ)^2) = _ at sc
  have cost : sumRow I g (fun i => (d i/σ)^2) = V/σ^2 := by
    unfold sumRow
    dsimp only [V,oldCost]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [cost,← form] at sc
  have cancel : y*σ^2/σ^2=y := by field_simp
  rw [cancel] at sc
  exact (mul_left_cancel₀ y0.ne' (sc.trans (mul_one y).symm))

#print axioms normalized_data
end
end KMeansPhysicalCopies
