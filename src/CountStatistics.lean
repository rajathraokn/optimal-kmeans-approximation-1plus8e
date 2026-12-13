import CountBounds
import StarChords

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansStageA KMeansChordObjective KMeansSignedGrid
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

omit [LinearOrder ι] in
theorem observed_raw (n : Counts ι κ) (D : ι → Finset κ) (β q : Point ι)
    (m : Option κ) (i : ι) (bp : 0<β i) :
    raw β q (n.coordinate D β q m) i=(n.observe D m i:ℚ) := by
  dsimp only [raw,Counts.coordinate]
  field_simp [bp.ne']
  ring

theorem observed_statistic (n : Counts ι κ) (A : Finset ι) (D : ι → Finset κ) (β q : Point ι)
    (g v w : ℚ) (m : Option κ) (pos : ∀ i ∈ A,0<β i) :
    let t := statistic A β q g v w
    t.shift+affineValue t.coeff (n.coordinate D β q m) t.indices =
      g*(∑ i ∈ A,(n.observe D m i:ℚ))-v := by
  dsimp only
  rw [statistic_value,Finset.sum_congr rfl (fun i hi => observed_raw n D β q m i (pos i hi))]

end KMeansStarPlan
