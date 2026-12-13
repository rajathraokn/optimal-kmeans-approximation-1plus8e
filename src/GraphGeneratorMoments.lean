import PhysicalStepEstimate

/-! The squared-distance graph generator has degree at most two in the edge
indicators. In its quadratic terms both edges have the same provider. -/
namespace KMeansPhysicalGenerator
open KMeansHistory KMeansFCI
open scoped BigOperators
noncomputable section

def SameMean (L M : Law Ω) (f : Ω → ℝ) : Prop := expect L f = expect M f

namespace SameMean
variable {L M : Law Ω} {f h : Ω → ℝ}

theorem const (a : ℝ) : SameMean L M (fun _ => a) := by
  simp [SameMean,exp_const]

theorem add (hf : SameMean L M f) (hh : SameMean L M h) :
    SameMean L M (fun x => f x+h x) := by
  unfold SameMean at *
  rw [exp_add,exp_add,hf,hh]

theorem scale (a : ℝ) (hf : SameMean L M f) : SameMean L M (fun x => a*f x) := by
  unfold SameMean at *
  rw [exp_mul,exp_mul,hf]

theorem rscale (hf : SameMean L M f) (a : ℝ) : SameMean L M (fun x => f x*a) := by
  simpa only [mul_comm a] using scale a hf

theorem sub (hf : SameMean L M f) (hh : SameMean L M h) :
    SameMean L M (fun x => f x-h x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hh.scale (-1))

theorem integral {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → Ω → ℝ)
    (ok : ∀ i, SameMean L M (v i)) :
    SameMean L M (fun x => integrate m (fun i => v i x)) := by
  unfold SameMean integrate avg
  rw [exp_sum,exp_sum]
  exact Finset.sum_congr rfl fun i _ => (ok i).scale (m i)

private theorem product_integral {ι : Type*} [Fintype ι] (m c : ι → ℝ)
    (e : ι → Ω → ℝ) (pair : ∀ i j, SameMean L M (fun x => e i x * e j x)) :
    SameMean L M (fun x => integrate m (fun i => e i x) * integrate m (fun j => c j * e j x)) := by
  have eq (x : Ω) : integrate m (fun i => e i x) * integrate m (fun j => c j * e j x) =
      integrate m (fun i => integrate m (fun j => c j*(e i x*e j x))) := by
    unfold integrate avg
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [eq]
  exact integral _ _ fun i => integral _ _ fun j => (pair i j).scale _

/-- All graph randomness in the generator is captured by these moments,
even when the two laws use different supports and weights. -/
theorem atGraph_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m c : ι → ℝ) (weights cap : κ → ℝ) (edge : Ω → ι → ι → ℝ) (ext : Ω → ι → κ → ℝ)
    (a B V before : ℝ)
    (inner : ∀ i j, SameMean L M (fun x => edge x i j))
    (outer : ∀ i z, SameMean L M (fun x => ext x i z))
    (pair : ∀ i j z, SameMean L M (fun x => ext x i z * ext x j z)) :
    SameMean L M (fun x => atGraph m c weights cap (edge x) (ext x) a B V before) := by
  unfold atGraph
  apply add
  · apply integral; intro j
    apply sub _ (const _)
    apply sub (const _)
    apply integral; intro i
    exact ((const 1).sub (inner i j)).rscale _
  · apply integral; intro z
    let X := fun x => integrate m (fun i => ext x i z)
    let Y := fun x => integrate m (fun i => c i*ext x i z)
    have hx : SameMean L M X := integral m _ fun i => outer i z
    have hy : SameMean L M Y := integral m _ fun i => (outer i z).scale (c i)
    have hxy : SameMean L M (fun x => X x*Y x) :=
      product_integral m c (fun i x => ext x i z) (fun i j => pair i j z)
    have cast (x : Ω) : B*X x*(V-Y x) = (B*V)*X x-B*(X x*Y x) := by ring
    change SameMean L M (fun x => X x*cap z-a*Y x-B*X x*(V-Y x))
    simp_rw [cast]
    exact ((hx.rscale _).sub (hy.scale _)).sub ((hx.scale _).sub (hxy.scale _))
end SameMean

#print axioms SameMean.atGraph_eq
end
end KMeansPhysicalGenerator
