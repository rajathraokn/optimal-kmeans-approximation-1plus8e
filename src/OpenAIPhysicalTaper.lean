import OpenAITaperNode
import OpenAISparseGraphInput

namespace KMeansPhysicalCopies
open KMeansRounding Finset OAI.MetricKMedian.Taper

/-- Instantiation for one physical k-means state. OpenAI's uniform mass is
the reciprocal of the number of copies per facility. -/
theorem physical_sourceMarginals_eq {F : Type*} [DecidableEq F] {Δ n : ℕ}
    [LinearOrder (Copy F Δ)] (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ)
    (mass : Δ ≤ A.card) (e : Fin n ≃o ↥A) (i h : Fin n) :
    sourceMarginals (1/(Δ:ℚ)) clock.τ (fun j => geom.d (e i).val.1 (e j).val.1)
      (univ.filter fun j => (e j).val.1 = (e i).val.1) Δ h =
      sparseGraphInput A geom clock e.toEquiv h i := by
  let S := A.filter (fun a => a.1 = (e i).val.1)
  have hown : S ⊆ A.filter (fun a => geom.d (e i).val.1 a.1 = 0) := by
    intro x hx
    obtain ⟨ha,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha, eq ▸ geom.diagonal _⟩
  have hc : S.card ≤ Δ := by
    have sub : S ⊆ slots Δ (e i).val.1 := fun x hx => (mem_slots x _).mpr (mem_filter.mp hx).2
    exact (card_le_card sub).trans_eq (card_slots ..)
  have hp : (0:ℚ) < Δ := by exact_mod_cast clock.positive
  have same : (univ.filter fun j : Fin n => (e j).val ∈ S) =
      (univ.filter fun j : Fin n => (e j).val.1 = (e i).val.1) := by
    ext j; simp [S]
  have result := KMeansPivot.OpenAITaper.sourceMarginals_eq_node A S (fun a => geom.d (e i).val.1 a.1)
    clock.τ (1 / (Δ:ℚ)) Δ e clock.taper.1 clock.taper.2 (one_div_pos.mpr hp)
    (by field_simp) mass (fun a _ => geom.nonnegative _ _) hown hc h
  rw [← same]
  unfold sparseGraphInput pivotNode clippedNode
  convert result using 2 <;> first | rfl | congr 2

#print axioms physical_sourceMarginals_eq
end KMeansPhysicalCopies
