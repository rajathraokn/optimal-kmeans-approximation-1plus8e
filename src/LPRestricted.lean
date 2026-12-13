import LPOutput
import DualBound
import NearestUnits

namespace KMeansNearestGrid
noncomputable section

theorem bill_positive {ι : Type*} (ordered : List ι) (cap price : ι → ℚ)
    (cap_pos : ∀ i, 0≤cap i) (price_pos : ∀ i, 0≤price i) :
    0 ≤ bill price (fill cap ordered 1) :=
  by
    unfold bill
    apply List.sum_nonneg
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact mul_nonneg (price_pos p.1) ((feasible cap ordered 1 zero_le_one (fun i _ => cap_pos i)).1 p hp).1
#print axioms bill_positive
end
end KMeansNearestGrid

namespace KMeansLP
open scoped BigOperators
open KMeansHistory KMeansNearestGrid

def extendZero [DecidableEq X] (S : Finset X) (v : S → ℚ) (j : X) : ℚ :=
  if h : j ∈ S then v ⟨j,h⟩ else 0

@[simp] theorem extend_mem [DecidableEq X] (S : Finset X) (v : S → ℚ) (j : S) :
    extendZero S v j = v j := by simp [extendZero,j.property]

theorem sum_extend [DecidableEq X] (S : Finset X) (v : S → ℚ) :
    (∑ j ∈ S, extendZero S v j) = ∑ j, v j := by
  rw [← Finset.sum_coe_sort]; simp

variable {X : Type*} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k : ℕ)
variable (W : Assignment (fun (j:C) (i:G) => d j i) k)

def fraction (j : X) : ℚ := unitCost G (extendZero G W.opening) (fun i => (d j i)^2)

theorem fraction_nonneg (j : X) : 0≤fraction d C G k W j := by
  let cap := extendZero G W.opening
  have capPos (i : X) : 0≤cap i := by
    by_cases mem : i ∈ G
    · simpa only [cap,extendZero,dif_pos mem] using (W.boxed ⟨i,mem⟩).1
    · simp [cap,extendZero,mem]
  exact bill_positive _ cap (fun i => (d j i)^2) capPos (fun i => sq_nonneg _)

theorem assignment_dual : dualCheck d C G (extendZero C W.α) (extendZero G W.μ) W.rent = true := by
  apply decide_eq_true
  refine ⟨W.dual_nonneg.1,?_⟩
  intro i hi
  let f : G := ⟨i,hi⟩
  have μ : extendZero G W.μ i = W.μ f := extend_mem G _ f
  rw [μ,← Finset.sum_coe_sort]
  simpa only [extend_mem] using And.intro (W.dual_nonneg.2 f) (W.dual_feasible f)

theorem assignment_value : dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent =
    ∑ j : C, ∑ i : G, W.assign j i*(d j i)^2 := by
  simp only [dualValue,sum_extend]
  exact W.value.symm

theorem assignment_floor_bound : (∑ j ∈ C, fraction d C G k W j) ≤
    dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent := by
  rw [assignment_value,← Finset.sum_coe_sort]
  apply Finset.sum_le_sum
  intro j _
  let v := extendZero G (W.assign j)
  have link i (hi : i ∈ G) : 0 ≤ v i ∧ v i ≤ extendZero G W.opening i := by
    simpa [v,extendZero,hi] using W.linked j ⟨i,hi⟩
  have unit : 1 ≤ ∑ i ∈ G, v i := (W.unit j).trans_eq (sum_extend G _).symm
  have b := unit_le_offer G (extendZero G W.opening) (fun i => (d j i)^2) v link (fun _ _ => sq_nonneg _) unit
  rw [← Finset.sum_coe_sort] at b
  simpa only [fraction,v,extend_mem,mul_comm] using b

theorem assignment_nonneg : 0 ≤ dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent := by
  rw [assignment_value]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (W.linked j i).1 (sq_nonneg _)

/-- Away from the direct zero-cost branch, a feasible exact primal/dual
pair has strictly positive value in a separating input metric. -/
theorem assignment_positive (separates : ∀ j i, d j i=0 → j=i) (hard : ¬(C ⊆ G ∧ C.card ≤ k)) :
    0 < dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent := by
  by_contra! h
  have zero := le_antisymm h (assignment_nonneg d C G k W)
  rw [assignment_value] at zero
  have nn j i : 0 ≤ W.assign j i*(d j i)^2 := mul_nonneg (W.linked j i).1 (sq_nonneg _)
  have atZero (j : C) (i : G) : W.assign j i*(d j i)^2=0 := by
    apply le_antisymm _ (nn j i)
    exact ((Finset.single_le_sum (fun a _ => nn j a) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => nn a b)) (Finset.mem_univ j))).trans_eq zero
  have off (j : C) (i : G) (ne : (j:X) ≠ i) : W.assign j i=0 :=
    (mul_eq_zero.mp (atZero j i)).resolve_right (pow_ne_zero _ (fun h => ne (separates _ _ h)))
  have sub : C ⊆ G := by
    intro j hj
    by_contra absent
    have q := W.unit ⟨j,hj⟩
    rw [Finset.sum_eq_zero (fun i _ => off ⟨j,hj⟩ i (fun eq => absent (by rw [show j=(i:X) from eq]; exact i.property)))] at q
    norm_num at q
  have high (j : C) : 1 ≤ extendZero G W.opening j := by
    let i : G := ⟨j,sub j.property⟩
    have unit := W.unit j
    have only : (∑ a, W.assign j a) = W.assign j i := Finset.sum_eq_single i
      (fun a _ ne => off j a (fun eq => ne (Subtype.ext eq.symm))) (by simp)
    rw [only] at unit
    exact (unit.trans (W.linked j i).2).trans_eq (extend_mem G _ i).symm
  have count := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => high j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,Finset.sum_coe_sort] at count
  have paid := Finset.sum_le_sum_of_subset_of_nonneg (f:=extendZero G W.opening) sub
    (fun i hi _ => by simpa [extendZero,hi] using (W.boxed ⟨i,hi⟩).1)
  rw [sum_extend] at paid
  apply hard
  exact ⟨sub,by exact_mod_cast (count.trans paid).trans W.cap⟩

#print axioms assignment_positive
end KMeansLP
