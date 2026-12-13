import StarCoordinates
import FarTransport

namespace KMeansStarPlan
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

def supplierPrice (direct : ι → ℚ) (bundle : κ → ℚ) (nearest : κ → κ) : Id ι κ → ℚ
  | .direct i => direct i
  | .transport _ t => bundle t
  | .extra t => bundle (nearest t)

theorem far_charge (F : Finset ι) (S : Finset κ) (unit : κ → Finset ι) (owner : ι → Option κ)
    (y direct : ι → ℚ) (charge : κ → ℚ) (nearest : κ → κ) (s : κ) (hs : s ∈ S)
    (γ scale B : ℚ) (one : 1≤B) (factor : scale≤B) (yn : ∀ i ∈ F,0≤y i)
    (price : ∀ i ∈ F,0≤direct i) (sub : unit s ⊆ F) (maps : ∀ i ∈ F,owner i ∈ S.insertNone)
    (owned : pieces F owner (some s) ⊆ unit s)
    (transport : ∀ t ∈ S,∀ i ∈ pieces (outside unit owner s) owner (some t),charge t≤B*direct i) :
    let E := coordinates F S owner
    let P := pieces F owner (some s)
    scale*(∑ i ∈ P,y i*direct i)+(∑ e ∈ E,if s ∈ targets S unit owner e then
        wt unit owner y γ e * supplierPrice direct charge nearest e else 0) ≤
      B*(∑ i ∈ unit s,y i*direct i)+γ*deficit unit owner y s*charge (nearest s) := by
  let A := outside unit owner s
  let U := pieces F owner none
  let P := pieces F owner (some s)
  let v := fun i => y i*direct i
  have inside : A ⊆ F := fun _ h => sub (Finset.mem_filter.mp h).1
  have positive (i : ι) (hi : i ∈ F) : 0≤v i := mul_nonneg (yn i hi) (price i hi)
  have dp : (∑ i ∈ U,if s ∈ targets S unit owner (.direct i) then
      wt unit owner y γ (.direct i)*supplierPrice direct charge nearest (.direct i) else 0)=
      ∑ i ∈ pieces A owner none,v i := by
    have eq : U.filter (· ∈ A) = pieces A owner none := by
      ext i
      simp only [U,pieces,Finset.mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨inside h.1,h.2⟩,h.1⟩⟩
    simp only [targets,wt,supplierPrice,Finset.mem_filter,hs,true_and,← Finset.sum_filter]
    rw [eq]
  have tr : (∑ z ∈ S,∑ t ∈ S,if s ∈ targets S unit owner (.transport z t) then
      wt unit owner y γ (.transport z t)*supplierPrice direct charge nearest (.transport z t) else 0)=
      ∑ t ∈ S,(∑ i ∈ pieces A owner (some t),y i)*charge t := by
    simp only [targets,wt,supplierPrice,Finset.mem_singleton]
    simp_rw [← Finset.ite_sum_zero]
    simp [hs,A]
  have ex : (∑ z ∈ S,if s ∈ targets S unit owner (.extra z) then
      wt unit owner y γ (.extra z)*supplierPrice direct charge nearest (.extra z) else 0)=
      γ*deficit unit owner y s*charge (nearest s) := by simp [targets,wt,supplierPrice,hs]
  have asub : A=unit s \ P := by
    ext i
    change (i ∈ (unit s).filter _) ↔ i ∈ unit s \ P
    simp only [Finset.mem_filter,Finset.mem_sdiff,P,pieces]
    exact ⟨fun h => ⟨h.1,fun v => h.2 v.2⟩,fun h => ⟨h.1,fun eq => h.2 ⟨sub h.1,eq⟩⟩⟩
  have total : (∑ i ∈ A,v i)+(∑ i ∈ P,v i)=∑ i ∈ unit s,v i := asub ▸ Finset.sum_sdiff owned
  have part := split A S owner v (fun i hi => maps i (inside hi))
  have bal : (∑ t ∈ S,(∑ i ∈ pieces A owner (some t),y i)*charge t) ≤
      B*(∑ t ∈ S,∑ i ∈ pieces A owner (some t),v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have cmp := mul_le_mul_of_nonneg_left (transport t ht i hi) (yn i (inside (Finset.mem_filter.mp hi).1))
    simpa only [v,mul_left_comm B] using cmp
  have unb := mul_le_mul_of_nonneg_right one (Finset.sum_nonneg (s:=pieces A owner none) (f:=v)
    fun i hi => positive i (inside (Finset.mem_filter.mp hi).1))
  have fixed := mul_le_mul_of_nonneg_right factor (Finset.sum_nonneg (s:=P) (f:=v)
    fun i hi => positive i (Finset.mem_filter.mp hi).1)
  dsimp only
  rw [coordinate_sum,finiteSum,dp,tr,ex]
  change scale*(∑ i ∈ P,v i)+_≤B*(∑ i ∈ unit s,v i)+_
  rw [← total,part,mul_add,mul_add]
  linarith only [bal,unb,fixed]

#print axioms far_charge
end KMeansStarPlan
