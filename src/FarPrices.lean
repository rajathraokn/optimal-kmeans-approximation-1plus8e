import FarCharge

namespace KMeansGridInput
open KMeansNearestPieces KMeansStarPlan KMeansConcreteBundles
open scoped BigOperators
variable {X : Type*} [LinearOrder X]
local instance : LinearOrder (Label X) := labelOrder

def nearestOther (S : Finset X) (d : X → X → ℚ) (s : X) :=
  let A := (S.erase s).filter (fun t => d s t=other S d s)
  if mem : A.Nonempty then A.min' mem else s

theorem nearest_other (S : Finset X) (d : X → X → ℚ) (s : X) (many : (S.erase s).Nonempty) :
    let t := nearestOther S d s
    t ∈ S ∧ t≠s ∧ d s t=other S d s := by
  let A := (S.erase s).filter (fun t => d s t=other S d s)
  obtain ⟨v,hv,ne,eq⟩ := (closest S d s many).1
  have hn : A.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,hv⟩,eq⟩⟩
  have h := Finset.mem_filter.mp (A.min'_mem hn)
  have eqPick : nearestOther S d s=A.min' hn := dif_pos hn
  dsimp only
  rw [eqPick]
  exact ⟨(Finset.mem_erase.mp h.1).2,(Finset.mem_erase.mp h.1).1,h.2⟩

theorem outside_gap (B : Setup X) (d : X → X → ℚ) (δ : ℚ) (s : X) (p : Label X)
    (chosen : B.bundle s=bundle B.reps d B.unit (fun a i => d a i.1) δ s)
    (owns : pieces B.facilities B.owner (some s)=B.bundle s)
    (hp : p ∈ outside B.unit B.owner s) : (B.reps.erase s).Nonempty ∧ δ*other B.reps d s<d s p.1 := by
  obtain ⟨inUnit,wrong⟩ := Finset.mem_filter.mp hp
  have missing : p ∉ B.bundle s := by
    rw [← owns]
    exact fun h => wrong (Finset.mem_filter.mp h).2
  rw [chosen,bundle] at missing
  split at missing
  · rename_i h
    exact ⟨h,lt_of_not_ge (fun near => missing (Finset.mem_filter.mpr ⟨inUnit,near⟩))⟩
  · exact False.elim (missing inUnit)

theorem deficit_bill (B : Setup X) (d : X → X → ℚ) (δ : ℚ) (s : X) (y : Label X → ℚ)
    (dn : 0≤δ) (nn : ∀ i j,0≤d i j) (mass : ∀ p ∈ B.unit s,0≤y p)
    (chosen : B.bundle s=bundle B.reps d B.unit (fun a i => d a i.1) δ s)
    (owns : pieces B.facilities B.owner (some s)=B.bundle s) :
    deficit B.unit B.owner y s*(δ*other B.reps d s)^2≤∑ p ∈ B.unit s,y p*(d s p.1)^2 := by
  let A := outside B.unit B.owner s
  have sub : A ⊆ B.unit s := Finset.filter_subset _ _
  unfold deficit
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum (g:=fun p => y p*(d s p.1)^2) _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => mul_nonneg (mass i hi) (sq_nonneg _)))
  intro p hp
  obtain ⟨many,dist⟩ := outside_gap B d δ s p chosen owns hp
  obtain ⟨t,_,_,eq⟩ := (closest B.reps d s many).1
  have nonneg : 0≤other B.reps d s := eq ▸ nn s t
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg dn nonneg) dist.le 2) (mass p (sub hp))

theorem outside_positive (B : Setup X) (s : X) (p : Label X) (y : Label X → ℚ)
    (hp : p ∈ outside B.unit B.owner s) (mass : ∀ p ∈ B.unit s,0<y p) : 0<deficit B.unit B.owner y s :=
  (mass p (Finset.mem_filter.mp hp).1).trans_le (Finset.single_le_sum (fun i hi => (mass i (Finset.mem_filter.mp hi).1).le) hp)

def farEstimate (B : Setup X) (d : X → X → ℚ) (y : Label X → ℚ) (j s : X) (γ p0 : ℚ) :=
  let price := fun p : Label X => (d j p.1)^2
  let sup := supplierPrice price (fun t => (unitRadius (B.bundle t) d j)^2) (nearestOther B.reps d)
  let E := coordinates B.facilities B.reps B.owner
  (1/p0)*(∑ p ∈ pieces B.facilities B.owner (some s),y p*price p)+∑ e ∈ E,
    if s ∈ targets B.reps B.unit B.owner e then wt B.unit B.owner y γ e*sup e else 0

#print axioms deficit_bill
end KMeansGridInput
