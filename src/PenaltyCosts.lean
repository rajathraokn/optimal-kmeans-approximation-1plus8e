import ClientObjectives
import GridParameters

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansGridPrecision
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
local notation "I" => Id ι κ

theorem target_units (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y : Point ι) (γ : ℚ) (Δ : ℕ) (s : κ) (hs : s ∈ S)
    (contained : ∀ t ∈ S,units t ⊆ F) (maps : ∀ i ∈ F,owner i ∈ S.insertNone) :
    let E := coordinates F S owner
    let D := targets S units owner
    (∑ e ∈ targetSet E D s,(Δ:ℚ)*wt units owner y γ e) =
      (Δ:ℚ)*((1+γ)*deficit units owner y s) := by
  dsimp only
  rw [← Finset.mul_sum,targetSet,Finset.sum_filter,coordinate_sum,target_supply F S units owner y γ contained maps s hs]

theorem penalty_start (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y : Point ι) (Δ : ℕ) (dp : 0<Δ) (h : ℚ) (hp : 0≤h) (P : Parameters Δ h)
    (contained : ∀ t ∈ S,units t ⊆ F) (maps : ∀ i ∈ F,owner i ∈ S.insertNone) :
    let γ := P.γ
    let q := fun i => (Δ:ℚ)*wt units owner y γ i
    let total := ∑ s ∈ S,deficit units owner y s
    let J := penaltyObjective F S units owner y γ (1/(Δ:ℚ))
    (if total=0 then 0 else 4/(γ*total))*(J.charge (fun _ => q)+J.noise q)≤h/4 := by
  let g := 1/(Δ:ℚ)
  let γ := P.γ
  let c := deficit units owner y
  let A := targetSet (coordinates F S owner) (targets S units owner)
  let q := fun i => (Δ:ℚ)*wt units owner y γ i
  have dn : (Δ:ℚ)≠0 := by exact_mod_cast dp.ne'
  have units' (s : κ) (hs : s ∈ S) : (∑ e ∈ A s,q e)=(Δ:ℚ)*((1+γ)*c s) :=
    target_units F S units owner y γ Δ s hs contained maps
  have centered (s : κ) (hs : s ∈ S) : 4*(g*(∑ e ∈ A s,q e)-(1+γ)*c s)^2=0 := by
    rw [units' s hs]
    dsimp [g]; field_simp [dn]; ring
  have noise (s : κ) (hs : s ∈ S) : 4*(g^2*(∑ e ∈ A s,q e))=4*g*(1+γ)*c s := by
    rw [units' s hs]
    dsimp [g]; field_simp [dn]
  simp only [penaltyObjective,RawObjective.charge,RawObjective.noise,List.map_nil,List.sum_nil,zero_add,
    List.map_map,Function.comp_def,sorted_sum]
  change (if (∑ s ∈ S,c s)=0 then 0 else 4/(γ*∑ s ∈ S,c s))*
      ((∑ s ∈ S,4*(g*(∑ e ∈ A s,q e)-(1+γ)*c s)^2)+∑ s ∈ S,4*(g^2*(∑ e ∈ A s,q e)))≤h/4
  rw [Finset.sum_eq_zero centered,zero_add,Finset.sum_congr rfl noise,← Finset.mul_sum]
  split
  · rw [zero_mul]; positivity
  · rename_i nz
    have eq : 4/(γ*∑ s ∈ S,c s)*(4*g*(1+γ)*∑ s ∈ S,c s)=16*g*(1+γ)/γ := by
      field_simp [nz,P.boost.1.ne',show γ≠0 from P.boost.1.ne']; ring
    rw [eq]
    exact P.penalty_bound

#print axioms penalty_start
end KMeansStarPlan
