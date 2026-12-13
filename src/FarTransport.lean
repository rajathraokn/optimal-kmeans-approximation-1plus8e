import FarUnits

namespace KMeansGridInput
open KMeansNearestPieces KMeansStarPlan KMeansConcreteBundles KMeansFarGrid
open scoped BigOperators
variable {X : Type*} [LinearOrder X]
local instance : LinearOrder (Label X) := labelOrder

theorem bundle_close (B : Setup X) (d : X → X → ℚ) (δ : ℚ) (s t : X) (hs : s ∈ B.reps)
    (ne : s≠t) (hp : 0≤δ) (sym : ∀ i j,d i j=d j i)
    (chosen : B.bundle t=bundle B.reps d B.unit (fun a i => d a i.1) δ t) (p : Label X) (mem : p ∈ B.bundle t) :
    d t p.1≤δ*d s t := by
  have another : (B.reps.erase t).Nonempty := ⟨s,Finset.mem_erase.mpr ⟨ne,hs⟩⟩
  rw [chosen,bundle,if_pos another] at mem
  have raw : d t p.1≤δ*other B.reps d t := (Finset.mem_filter.mp mem).2
  exact raw.trans (mul_le_mul_of_nonneg_left ((closest B.reps d t another).2 s hs ne |>.trans_eq (sym t s)) hp)

theorem transport_pieces (B : Setup X) (d : X → X → ℚ) (δ lam : ℚ) (s t j : X) (hs : s ∈ B.reps)
    (ne : s≠t) (hp : 0≤δ) (den : 0<1-lam-δ) (close : d j s≤lam*d s t)
    (nn : ∀ i j,0≤d i j) (sym : ∀ i j,d i j=d j i) (tri : ∀ i j k,d i j≤d i k+d j k)
    (chosen : B.bundle t=bundle B.reps d B.unit (fun a i => d a i.1) δ t)
    (p v : Label X) (old : p ∈ B.bundle t) (next : v ∈ B.bundle t) :
    (d j v.1)^2≤(1+2*δ/(1-lam-δ))^2*(d j p.1)^2 := by
  have pclose := bundle_close B d δ s t hs ne hp sym chosen p old
  have vclose := bundle_close B d δ s t hs ne hp sym chosen v next
  apply transported _ _ (d s t) (d p.1 v.1) (d j s) δ lam hp den close
  · linarith only [tri s t p.1,tri s p.1 j,pclose,sym s j,sym p.1 j]
  · linarith only [tri p.1 v.1 t,pclose,vclose,sym p.1 t,sym v.1 t]
  · linarith only [tri j v.1 p.1,sym v.1 p.1]
  · exact nn _ _

#print axioms transport_pieces
end KMeansGridInput
