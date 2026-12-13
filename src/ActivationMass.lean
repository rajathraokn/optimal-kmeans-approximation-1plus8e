import StarCoordinates
import ClipHandoff

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansChordObjective KMeansSignedGrid KMeansClipHandoff
open scoped BigOperators
variable [LinearOrder ι] [LinearOrder κ]

def incomingCount (E : Finset (Id ι κ)) (demand : Id ι κ → κ → ℕ) (s : κ) :=
  ∑ e ∈ E,demand e s

def netCount (S : Finset κ) (nominal : Id ι κ → ℕ) (demand : Id ι κ → κ → ℕ) (e : Id ι κ) : ℚ :=
  flag e*(nominal e:ℚ)-∑ s ∈ S,(demand e s:ℚ)

theorem activation_identity (F : Finset ι) (S : Finset κ) (owner : ι → Option κ)
    (nominal : Id ι κ → ℕ) (demand : Id ι κ → κ → ℕ) (Δ : ℕ) :
    let E := coordinates F S owner
    rawMass F S owner Δ (fun i => nominal (.direct i)) (incomingCount E demand) =
      (S.card:ℚ)+(1/(Δ:ℚ))*(∑ e ∈ E,netCount S nominal demand e) := by
  let E := coordinates F S owner
  have opened : (∑ e ∈ E,flag e*(nominal e:ℚ))=∑ i ∈ pieces F owner none,(nominal (.direct i):ℚ) := by
    rw [coordinate_sum]; simp [finiteSum,flag]
  have clients : (∑ s ∈ S,(incomingCount E demand s:ℚ))=∑ e ∈ E,∑ s ∈ S,(demand e s:ℚ) := by
    simp only [incomingCount,Nat.cast_sum]; rw [Finset.sum_comm]
  change (1/(Δ:ℚ))*(∑ i ∈ pieces F owner none,(nominal (.direct i):ℚ))+
      (∑ s ∈ S,(1-(incomingCount E demand s:ℚ)/Δ))= S.card + (1/(Δ:ℚ))*(∑ e ∈ E,netCount S nominal demand e)
  simp only [netCount,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.sum_div]
  rw [opened,← clients]
  ring

/-- The budget used by the physical grid for the three-block rounding of the
actual star table. The only settlement error is a single special star. -/
theorem activation_raw_bound (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y : Point ι) (γ : ℚ) (Δ : ℕ) (dp : 0<Δ)
    (nominal : Id ι κ → ℕ) (demand : Id ι κ → κ → ℕ)
    (base : Quadratic (Id ι κ)) (ts : List (Term (Id ι κ)))
    (contained : ∀ s ∈ S,units s ⊆ F) (bundle : ∀ s ∈ S,pieces F owner (some s) ⊆ units s)
    (unit : ∀ s ∈ S,∑ i ∈ units s,y i=1) (maps : ∀ i ∈ F,owner i ∈ S.insertNone)
    (pos : ∀ e ∈ coordinates F S owner, 0≤wt units owner y γ e)
    (baseOk : let E := coordinates F S owner; let u := signed S units owner
      ∀ a ∈ [plusSet E u,freeSet E u,minusSet E u],base.admissible a)
    (terms : ∀ t ∈ ts, 0≤t.weight ∧ t.indices.Nodup ∧ ∀ i ∈ t.indices,∀ j ∈ t.indices,0≤t.coeff i*t.coeff j)
    (settlement :
      let E := coordinates F S owner
      let u := signed S units owner
      let X := planned E u (fun e => (Δ:ℚ)*wt units owner y γ e) base ts
      let z := netCount S nominal demand
      (∀ i ∈ E,z i=u i*X i) ∨ ∃ e ∈ E,z e-u e*X e<2 ∧ ∀ i ∈ E,i≠e → z i=u i*X i) :
    rawMass F S owner Δ (fun i => nominal (.direct i)) (incomingCount (coordinates F S owner) demand) <
      (∑ i ∈ F,y i)-γ*(∑ s ∈ S,deficit units owner y s)+3*(1/(Δ:ℚ)) := by
  let E := coordinates F S owner
  let u := signed S units owner
  let q := fun e => (Δ:ℚ)*wt units owner y γ e
  let g := 1/(Δ:ℚ)
  have dn : (0:ℚ)<Δ := by exact_mod_cast dp
  have gp : 0<g := div_pos one_pos dn
  have ref : (∑ i ∈ F,y i)-γ*(∑ s ∈ S,deficit units owner y s)=
      (S.card:ℚ)+g*(∑ i ∈ E,u i*q i) := by
    have scale (e : Id ι κ) : g*(u e*q e)=u e*wt units owner y γ e := by
      dsimp only [g,q]; field_simp
    calc
      _ = (S.card:ℚ)+(∑ e ∈ E,u e*wt units owner y γ e) := by
        rw [coordinate_sum]
        exact (signed_identity F S units owner y γ contained bundle unit maps).symm
      _ = _ := by
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => (scale e).symm
  have round := signed_change E u q base ts (fun i _ => positive_signed S units owner i)
    (fun e he => mul_nonneg dn.le (pos e he)) baseOk terms
  rw [activation_identity]
  exact raw_bound E u q _ (netCount S nominal demand) g _ _ gp ref round settlement

#print axioms activation_raw_bound
end KMeansStarPlan
