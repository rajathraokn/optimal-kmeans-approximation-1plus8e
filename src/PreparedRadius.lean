import CompletedPlan
import TerminalCost
import PhysicalTimeAdvance

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped Classical
noncomputable section

/-- Rational data for a prepared instance restricted to one candidate set. -/
structure PreparedRun (F X : Type*) (Δ : ℕ) where
  site : F → X
  fallback : F
  initial : State F X Δ
  clients : Finset X
  size : ∀ j ∈ clients, (initial.old j).card=Δ

variable [PseudoMetricSpace X]
variable (U : PreparedRun F X Δ) (d : X → X → ℚ)
variable (metric : ∀ i j, (d i j:ℝ)=dist i j)

def PreparedRun.geometry : Geometry F where
  d i j := d (U.site i) (U.site j)
  nonnegative i j := by
    have : (0:ℝ)≤d (U.site i) (U.site j) := by rw [metric]; exact dist_nonneg
    exact_mod_cast this
  diagonal i := by
    apply Rat.cast_injective (α:=ℝ)
    simp [metric]

def PreparedRun.radius (j : X) : ℚ :=
  let v := (U.initial.old j).image (fun u => d j (U.site u.1))
  if h : v.Nonempty then v.max' h else 0

def PreparedRun.initialCost (j : X) : ℝ :=
  oldCost (1/(Δ:ℝ)) (fun u => dist j (U.site u.1)^2) (U.initial.old j)

include metric in
theorem PreparedRun.radius_spec (dp : 0<Δ) (j : X) (hj : j ∈ U.clients) :
    0≤U.radius d j ∧ (∀ i ∈ U.initial.old j, dist j (U.site i.1)≤(U.radius d j:ℝ)) ∧
    (U.radius d j:ℝ)^2 ≤ (Δ:ℝ)*U.initialCost j := by
  let I := U.initial.old j
  let v := I.image (fun i => d j (U.site i.1))
  have ne : I.Nonempty := Finset.card_pos.mp ((U.size j hj).symm ▸ dp)
  have vn : v.Nonempty := ne.image _
  have rm : U.radius d j=v.max' vn := dif_pos vn
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (Finset.max'_mem v vn)
  have rad : (U.radius d j:ℝ)=dist j (U.site i.1) := by rw [rm,← eq,metric]
  have dpR : (0:ℝ)<Δ := by exact_mod_cast dp
  refine ⟨?_,?_,?_⟩
  · have h : (0:ℝ)≤U.radius d j := rad ▸ dist_nonneg
    exact_mod_cast h
  · intro a ha
    rw [← metric,rm]
    exact_mod_cast Finset.le_max' v _ (Finset.mem_image_of_mem _ ha)
  · rw [rad]
    have h := Finset.single_le_sum (s:=I) (f:=fun a => dist j (U.site a.1)^2)
      (fun a _ => sq_nonneg _) hi
    apply h.trans_eq
    change _ = (Δ:ℝ)*(∑ a ∈ I, (1/(Δ:ℝ))*dist j (U.site a.1)^2)
    rw [← Finset.mul_sum,← mul_assoc,mul_one_div_cancel dpR.ne',one_mul]

#print axioms PreparedRun.radius_spec
end
end KMeansPhysicalCopies
