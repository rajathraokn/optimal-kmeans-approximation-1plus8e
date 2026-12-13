import Stars
import EstimatorBridge

namespace KMeansStarPlan
open scoped BigOperators
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

def pieceMass (A : Finset ι) (owner : ι → Option κ) (y : ι → ℚ) (t : Option κ) :=
  ∑ i ∈ pieces A owner t,y i

def overlap (A F : Finset ι) (owner : ι → Option κ) (y : ι → ℚ) (s : κ) :=
  pieceMass A owner y (some s)/pieceMass F owner y (some s)

omit [DecidableEq ι] in
/-- The near-client coefficients in GP.14 come from the original client
unit and actual representative bundles. The same coefficients supply
the mass identity used after clipping in GP.27. -/
theorem near_overlap (A F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (y : ι → ℚ)
    (c : κ → ℚ) (p0 : ℚ) (hp : 0<p0) (sub : A ⊆ F) (nn : ∀ i ∈ F,0≤y i)
    (maps : ∀ i ∈ F,owner i ∈ S.insertNone) (unit : ∑ i ∈ A,y i=1)
    (bundle : ∀ s ∈ S,pieceMass F owner y (some s)=1-c s)
    (lower : ∀ s ∈ S,p0≤pieceMass F owner y (some s)) :
    let U := pieceMass A owner y none
    let w := overlap A F owner y
    0≤U ∧ U≤1 ∧ (∀ s ∈ S,0≤w s) ∧ (∑ s ∈ S,w s)≤1/p0 ∧ U+(∑ s ∈ S,w s*(1-c s))=1 := by
  let a := fun s : κ => pieceMass A owner y (some s)
  let p := fun s : κ => pieceMass F owner y (some s)
  let U := pieceMass A owner y none
  let w := overlap A F owner y
  have pos (s) (hs : s ∈ S) : 0<p s := hp.trans_le (lower s hs)
  have nonneg (t : Option κ) : 0≤pieceMass A owner y t :=
    Finset.sum_nonneg fun i hi => nn i (sub (Finset.mem_filter.mp hi).1)
  have split := split A S owner y (fun i hi => maps i (sub hi))
  change (∑ i ∈ A,y i)=U+∑ s ∈ S,a s at split
  rw [unit] at split
  have an := Finset.sum_nonneg (s:=S) (f:=a) (fun s _ => nonneg (some s))
  have un : 0≤U := nonneg none
  have part (s : κ) (hs : s ∈ S) : w s*(1-c s)=a s := by
    rw [← bundle s hs]
    exact div_mul_cancel₀ _ (pos s hs).ne'
  have cmp (s : κ) (hs : s ∈ S) : w s≤a s/p0 := div_le_div_of_nonneg_left (nonneg _) hp (lower s hs)
  refine ⟨un,by linarith only [split,an],fun s hs => div_nonneg (nonneg _) (pos s hs).le,?_,?_⟩
  · have le := Finset.sum_le_sum cmp
    rw [← Finset.sum_div] at le
    exact le.trans (div_le_div_of_nonneg_right (by linarith only [split,un]) hp.le)
  · change U+(∑ s ∈ S,w s*(1-c s))=1
    rw [Finset.sum_congr rfl part]
    exact split.symm

#print axioms near_overlap
end KMeansStarPlan
