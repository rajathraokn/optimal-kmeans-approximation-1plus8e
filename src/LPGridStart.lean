import LPRestricted
import GridParameters
import InputToStars

namespace KMeansLP
open KMeansHistory KMeansNearestPieces KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces
open scoped BigOperators

variable [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k : ℕ)
variable (W : Assignment (fun (j:C) (i:G) => d j i) k)

def lpFloor (h : ℚ) : ℚ :=
  h*dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent/(C.card+1)

omit [LinearOrder X] in
theorem hard_nonempty (hard : ¬(C ⊆ G ∧ C.card≤k)) : C.Nonempty := by
  by_contra empty
  have eq := Finset.not_nonempty_iff_eq_empty.mp empty
  subst C
  exact hard (by simp)

theorem floor_init (h : ℚ) (hp : 0<h) (separated : ∀ i j, d i j=0 → i=j)
    (hard : ¬(C ⊆ G ∧ C.card≤k)) :
    0<lpFloor d C G k W h ∧ (C.card:ℚ)*lpFloor d C G k W h ≤
      h*dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent := by
  have pos := assignment_positive d C G k W separated hard
  let V := h*dualValue C G k (extendZero C W.α) (extendZero G W.μ) W.rent
  have vp : 0<V := mul_pos hp pos
  have div : (0:ℚ)<C.card+1 := by positivity
  have size : (C.card:ℚ)≤C.card+1 := by linarith
  change 0<V/(C.card+1) ∧ (C.card:ℚ)*(V/(C.card+1))≤V
  refine ⟨div_pos vp div,?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ div).mpr
  simpa only [mul_comm V] using mul_le_mul_of_nonneg_right size vp.le

theorem opening_data (cn : C.Nonempty) :
    (∀ i ∈ G, 0≤extendZero G W.opening i ∧ extendZero G W.opening i≤1) ∧
    1≤∑ i ∈ G,extendZero G W.opening i ∧ (∑ i ∈ G,extendZero G W.opening i)≤k := by
  obtain ⟨j,hj⟩ := cn
  rw [sum_extend]
  refine ⟨fun i hi => ?_,(W.unit ⟨j,hj⟩).trans (Finset.sum_le_sum (fun i _ => (W.linked ⟨j,hj⟩ i).2)),W.cap⟩
  simpa only [extendZero,dif_pos hi] using W.boxed ⟨i,hi⟩

/-- On a hard restriction the LP output itself supplies each hypothesis
of the finite star construction, including positive normalization. -/
theorem lp_star_data (h : ℚ) (hp : 0<h) (P : Parameters Δ h)
    (separated : ∀ i j, d i j=0 → i=j) (hard : ¬(C ⊆ G ∧ C.card≤k))
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j)
    (tri : ∀ i j k,d i j≤d i k+d j k) :
    let floor := lpFloor d C G k W h
    let B := prepare C G d (extendZero G W.opening) floor P.M P.δ
    let size := fun p : Label X => heft p.2
    0<floor ∧ 0<∑ j ∈ C,B.floorCost j ∧ B.facilities.card≤G.card*(C.card+1) ∧
      (∑ p ∈ B.facilities,size p)≤k ∧
      (∀ j ∈ C,(∑ p ∈ B.unit j,size p)=1 ∧ (∑ p ∈ B.unit j,(d j p.1)^2*size p)=fraction d C G k W j ∧
        ∃ s ∈ B.reps,B.floorCost s≤B.floorCost j ∧ (d s j)^2≤4*P.M^2*B.floorCost j) ∧
      (∀ s ∈ B.reps,0≤deficit B.unit B.owner size s ∧ (1+P.γ)*deficit B.unit B.owner size s≤1/4) := by
  let floor := lpFloor d C G k W h
  let y := extendZero G W.opening
  let B := prepare C G d y floor P.M P.δ
  have cn := hard_nonempty C G k hard
  have fpos := (floor_init d C G k W h hp separated hard).1
  obtain ⟨opened,one,cap⟩ := opening_data d C G k W cn
  have pm : 0<P.M := lt_of_lt_of_le (div_pos (by norm_num) P.delta.1) P.length.1
  obtain ⟨card,mass,_,client,rep,_,_⟩ := construct_stars C G d y floor P.M P.δ P.γ
    (fun i hi => (opened i hi).1) one fpos.le diag sym nn tri P.delta.1 (by linarith only [P.delta.2]) pm
  have row (j : X) : 0<B.floorCost j := fpos.trans_le (le_max_right _ _)
  have total : 0<∑ j ∈ C,B.floorCost j := by
    obtain ⟨a,ha⟩ := cn
    exact (row a).trans_le (Finset.single_le_sum (fun i _ => (row i).le) ha)
  refine ⟨fpos,total,card,mass.le.trans cap,client,?_⟩
  intro s hs
  obtain ⟨_,_,lo,hi⟩ := rep s hs
  exact ⟨lo,(mul_le_mul_of_nonneg_left hi (by linarith only [P.boost.1])).trans P.deficit⟩

#print axioms lp_star_data
end KMeansLP
