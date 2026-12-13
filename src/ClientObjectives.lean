import FarPrices
import NearPieces
import RawCosts

namespace KMeansStarPlan
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
local notation "I" => Id ι κ

def directLabel : ι ↪ I := ⟨Id.direct,fun _ _ h => Id.direct.inj h⟩

def targetSet (E : Finset I) (D : I → Finset κ) (s : κ) := E.filter (fun e => s ∈ D e)

/-- GP.14 has one direct nominal mass square and one incoming activation
square per representative. Every linear charge uses the physical label. -/
def nearObjective (A F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y price : ι → ℚ) (g p0 L ν : ℚ) : RawObjective I κ :=
  let E := coordinates F S owner
  let direct := pieces A owner none
  let U := pieceMass A owner y none
  let w := overlap A F owner y
  let k := 1/p0
  let terms := (S.sort (· ≤ ·)).map fun t =>
    (⟨some t,targetSet E (targets S units owner) t,g,deficit units owner y t,
      L*(2*k*w t)/(4*ν)⟩ : MassTerm I κ)
  ⟨k*(∑ i ∈ A \ direct,y i*price i)+L*(g*k/(4*ν)+ν),
    (direct.sort (· ≤ ·)).map (fun i => ⟨none,.direct i,g*price i⟩),
    ⟨none,direct.map directLabel,g,U,L*2/(4*ν)⟩::terms⟩

def farObjective (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y price : ι → ℚ) (supplier : I → ℚ) (s : κ) (g p0 : ℚ) : RawObjective I κ :=
  let A := targetSet (coordinates F S owner) (targets S units owner) s
  ⟨(1/p0)*(∑ i ∈ pieces F owner (some s),y i*price i),
    (A.sort (· ≤ ·)).map (fun e => ⟨some s,e,g*supplier e⟩),[]⟩

def penaltyObjective (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y : ι → ℚ) (γ g : ℚ) : RawObjective I κ :=
  let E := coordinates F S owner
  ⟨0,[],(S.sort (· ≤ ·)).map fun s =>
    ⟨some s,targetSet E (targets S units owner) s,g,(1+γ)*deficit units owner y s,4⟩⟩

theorem far_value (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y price : ι → ℚ) (sup : I → ℚ) (s : κ) (g p0 : ℚ) (x : Option κ → KMeansLinkedGrid.Point I) :
    (farObjective F S units owner y price sup s g p0).charge x=
      (1/p0)*(∑ i ∈ pieces F owner (some s),y i*price i)+
        ∑ e ∈ coordinates F S owner,if s ∈ targets S units owner e then g*sup e*x (some s) e else 0 := by
  simp only [RawObjective.charge,farObjective,List.map_nil,List.sum_nil,add_zero,List.map_map,Function.comp_def,
    sorted_sum,targetSet,Finset.sum_filter]

theorem far_noise (F : Finset ι) (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (y price : ι → ℚ) (sup : I → ℚ) (s : κ) (g p0 : ℚ) (q : KMeansLinkedGrid.Point I) :
    (farObjective F S units owner y price sup s g p0).noise q=0 := rfl

#print axioms far_value
end KMeansStarPlan
