import InputToStars
import FarGeometry

namespace KMeansGridInput
open KMeansNearestPieces KMeansStarPlan KMeansConcreteBundles KMeansFarGrid
open scoped BigOperators
variable {X : Type*} [LinearOrder X]
local instance : LinearOrder (Label X) := labelOrder

def unitRadius (A : Finset (Label X)) (d : X → X → ℚ) (s : X) :=
  (insert 0 (A.image (fun p => d s p.1))).max' (Finset.insert_nonempty _ _)

omit [LinearOrder X] in
theorem radius_pos (A : Finset (Label X)) (d : X → X → ℚ) (s : X) : 0≤unitRadius A d s :=
  Finset.le_max' _ 0 (Finset.mem_insert_self ..)

omit [LinearOrder X] in
theorem radius_inside (A : Finset (Label X)) (d : X → X → ℚ) (s : X) (p : Label X) (hp : p ∈ A) :
    d s p.1≤unitRadius A d s :=
by
  unfold unitRadius
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,hp,rfl⟩)

theorem radius_outside (C : Finset X) (d : X → X → ℚ) (M : ℚ) (B : Setup X) (geo : Geometry C d M B)
    (s : X) (hs : s ∈ C) (a : Label X) (ha : a ∈ B.facilities) (away : a ∉ B.unit s) (nn : ∀ i j,0≤d i j) :
    unitRadius (B.unit s) d s≤d s a.1 := by
  apply Finset.max'_le
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl|value
  · exact nn _ _
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp value
    nlinarith only [geo.nearest s hs p hp a ha away,nn s p.1,nn s a.1]

def farScale (B : Setup X) (d : X → X → ℚ) (y : Label X → ℚ) (s : X) :=
  if deficit B.unit B.owner y s=0 then unitRadius (B.unit s) d s else other B.reps d s

theorem scale_radius (B : Setup X) (d : X → X → ℚ) (δ : ℚ) (y : Label X → ℚ) (s : X)
    (small : δ≤1) (chosen : B.bundle s=bundle B.reps d B.unit (fun s i => d s i.1) δ s)
    (owns : pieces B.facilities B.owner (some s)=B.bundle s) :
    δ*farScale B d y s≤unitRadius (B.unit s) d s := by
  unfold farScale
  split
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right small (radius_pos (B.unit s) d s)
  · rename_i nz
    have nonempty : (outside B.unit B.owner s).Nonempty := by
      by_contra empty
      exact nz (by simp [deficit,Finset.not_nonempty_iff_eq_empty.mp empty])
    obtain ⟨p,hp⟩ := nonempty
    obtain ⟨inUnit,wrong⟩ := Finset.mem_filter.mp hp
    have missing : p ∉ B.bundle s := by
      rw [← owns]
      exact fun h => wrong (Finset.mem_filter.mp h).2
    rw [chosen] at missing
    unfold bundle at missing
    split at missing
    · have strict : δ*other B.reps d s<d s p.1 := lt_of_not_ge (fun near => missing (Finset.mem_filter.mpr ⟨inUnit,near⟩))
      exact strict.le.trans (radius_inside _ _ _ p inUnit)
    · exact False.elim (missing inUnit)

/-- The LP order of the actual split pieces proves GP.24 even when a
piece on either side ties at the representative's outer radius. -/
theorem far_unit_cost (C : Finset X) (d : X → X → ℚ) (M : ℚ) (B : Setup X) (geo : Geometry C d M B)
    (s j : X) (hs : s ∈ C) (y : Label X → ℚ) (lam : ℚ)
    (nn : ∀ i j,0≤d i j) (sym : ∀ i j,d i j=d j i) (tri : ∀ i j k,d i j≤d i k+d j k)
    (yn : ∀ p ∈ B.facilities,0≤y p) (mass : ∑ p ∈ B.unit s,y p=∑ p ∈ B.unit j,y p)
    (lo : 0≤lam) (hi : lam<1) (close : d j s≤lam*unitRadius (B.unit s) d s) :
    (∑ p ∈ B.unit s,y p*(d j p.1)^2)≤((1+lam)/(1-lam))^2*(∑ p ∈ B.unit j,y p*(d j p.1)^2) := by
  apply far_exchange _ _ _ (fun p => d s p.1) (fun p => d j p.1) _ (d j s) _
    (fun p hp => yn p ((Finset.union_subset (geo.units_in s) (geo.units_in j)) hp))
    (fun _ _ => nn _ _) mass (radius_inside (B.unit s) d s)
    (fun p hp out => radius_outside C d M B geo s hs p (geo.units_in j hp) out nn)
    _ _ (radius_pos _ _ _) (nn _ _) lo hi close
  · intro p _
    linarith only [tri j p.1 s,sym p.1 s]
  · intro p _
    linarith only [tri s p.1 j,sym s j,sym p.1 j]

omit [LinearOrder X] in
theorem far_distance (D V R K M T δ : ℚ) (dn : 0≤D) (kn : 0≤K) (mp : 0<M) (tp : 0<T) (dp : 0<δ)
    (close : D^2≤4*M^2*V) (far : T^2*V<K^2) (radius : δ*K≤R) :
    D≤(2*M/(δ*T))*R ∧ D≤(2*M/T)*K := by
  have cmp : (D*T)^2<(2*M*K)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right close (sq_nonneg T),mul_lt_mul_of_pos_left far
      (show 0<4*M^2 by positivity)]
  have strict : D*T<2*M*K := (sq_lt_sq₀ (mul_nonneg dn tp.le) (by positivity)).mp cmp
  constructor
  · have num : D*(δ*T)≤2*M*R := by
      nlinarith only [mul_le_mul_of_nonneg_right strict.le dp.le,
        mul_le_mul_of_nonneg_left radius (show 0≤2*M by linarith)]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (mul_pos dp tp)).mpr num
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ tp).mpr strict.le

theorem scale_nonneg (B : Setup X) (d : X → X → ℚ) (y : Label X → ℚ) (s : X) (nn : ∀ i j,0≤d i j) :
    0≤farScale B d y s := by
  unfold farScale
  split
  · exact radius_pos _ _ _
  · unfold other
    split
    · rename_i h
      obtain ⟨t,_,eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image (d s)))
      rw [← eq]
      exact nn _ _
    · norm_num

/-- Using the actual squared far test and representative closeness at a
client, compare its old representative unit with its own assignment. -/
theorem far_comparison (C : Finset X) (d : X → X → ℚ) (M T δ : ℚ) (B : Setup X) (geo : Geometry C d M B)
    (s j : X) (hs : s ∈ B.reps) (y : Label X → ℚ) (mp : 0<M) (tp : 0<T) (dp : 0<δ) (du : δ≤1)
    (small : 2*M/(δ*T)<1) (nn : ∀ i j,0≤d i j) (sym : ∀ i j,d i j=d j i)
    (tri : ∀ i j k,d i j≤d i k+d j k) (yn : ∀ p ∈ B.facilities,0≤y p)
    (mass : ∑ p ∈ B.unit s,y p=∑ p ∈ B.unit j,y p)
    (chosen : B.bundle s=bundle B.reps d B.unit (fun s i => d s i.1) δ s)
    (owns : pieces B.facilities B.owner (some s)=B.bundle s)
    (rep : (d s j)^2≤4*M^2*B.floorCost j)
    (far : T^2*B.floorCost j<(farScale B d y s)^2) :
    let a := 2*M/(δ*T)
    (∑ p ∈ B.unit s,y p*(d j p.1)^2)≤((1+a)/(1-a))^2*(∑ p ∈ B.unit j,y p*(d j p.1)^2) ∧
      d j s≤(2*M/T)*farScale B d y s := by
  have distBound := far_distance (d j s) _ _ _ M T δ (nn j s) (scale_nonneg B d y s nn) mp tp dp
    (by simpa only [sym j s] using rep) far (scale_radius B d δ y s du chosen owns)
  exact ⟨far_unit_cost C d M B geo s j (geo.reps_in hs) y _ nn sym tri yn mass (by positivity) small distBound.1,distBound.2⟩

#print axioms far_comparison
#print axioms scale_radius
#print axioms far_unit_cost
end KMeansGridInput
