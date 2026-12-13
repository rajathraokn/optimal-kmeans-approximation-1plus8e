import BackupHistories
namespace KMeansPhysicalCopies
open KMeansHistory KMeansCompletion
open scoped Classical
noncomputable section

theorem connection_le [DecidableEq X] [PseudoMetricSpace X] (S : Finset X) (j f : X) (hf : f ∈ S)
    (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j) :
    (clientCost d j S:ℝ) ≤ dist j f ^ 2 := by
  let ne : S.Nonempty := ⟨f,hf⟩
  let ds := S.image (d j)
  let lo := ds.min' (ne.image _)
  have m : lo ∈ ds := Finset.min'_mem _ _
  obtain ⟨x,_,eq⟩ := Finset.mem_image.mp m
  have pos : 0 ≤ (lo:ℝ) := by rw [← eq,metric]; exact dist_nonneg
  have le : (lo:ℝ) ≤ (d j f:ℝ) := by exact_mod_cast Finset.min'_le ds (d j f) (Finset.mem_image_of_mem _ hf)
  rw [metric] at le
  simpa only [clientCost,dite_eq_left ne,Rat.cast_pow] using pow_le_pow_left₀ pos le 2

/-- Terminal field of ClientWitness, evaluated on the selected facilities
of the actual physical run. The witness of first removal is supplied
by protected_history. The truncation floor is represented by R'. -/
theorem terminal_cost [LinearOrder F] [LinearOrder J] [PseudoMetricSpace X] [DecidableEq X]
    (C : Finset J) (original : J → Finset (Copy F Δ)) (R : J → ℚ) (fallback : F)
    (T : Tracked F J Δ) (dp : 0<Δ) (size : ∀ i ∈ C, (original i).card=Δ)
    (site : F → X) (client : J → X) (d : X → X → ℚ)
    (metric : ∀ i j, (d i j:ℝ)=dist i j)
    (near : ∀ i ∈ C, ∀ t ∈ original i, dist (client i) (site t.1)≤(R i:ℝ))
    (j : J) (hj : j ∈ C) (a R' : ℝ) (na : 0≤a) (rp : 0≤R j) (rr : (R j:ℝ)≤R')
    (sub : T.phys.old j ⊆ original j)
    (backup : hasBackup (original j) j (client j) site (R j:ℝ) T) :
    let S := physicalCenters C original R fallback T.phys
    let price := fun f => dist (client j) (site f)^2
    let g := 1/(Δ:ℝ)
    let y := oldMass g (T.alive j)
    let cap := physicalCap T.phys.active (25*R'^2) price
    (clientCost d (client j) (S.image site):ℝ) ≤
      a*oldCost g (fun t => price t.1) (T.alive j) + (1-y)*cap + 25*R'^2*y
 := by
  let S := physicalCenters C original R fallback T.phys
  let price := fun f => dist (client j) (site f)^2
  let g := 1/(Δ:ℝ)
  let y := oldMass g (T.alive j)
  let cap := physicalCap T.phys.active (25*R'^2) price
  let cost : ℝ := clientCost d (client j) (S.image site)
  let V := oldCost g (fun t => price t.1) (T.alive j)
  change cost ≤ a*V+(1-y)*cap+25*R'^2*y
  obtain ⟨_,full,_,_,covered⟩ := physicalCenters_spec C original R fallback T.phys dp size site client near
  have opened (f) (hf : f ∈ S) : cost ≤ price f :=
    connection_le _ _ _ (Finset.mem_image_of_mem _ hf) d metric
  have dn : (0:ℝ)<Δ := by exact_mod_cast dp
  have gn : 0≤g := by dsimp [g]; positivity
  have v0 : 0≤V := Finset.sum_nonneg fun t _ => mul_nonneg gn (sq_nonneg _)
  have y0 : 0≤y := mul_nonneg gn (Nat.cast_nonneg _)
  have y1 : y≤1 := by
    have sz := (Finset.card_le_card ((T.within j).trans sub)).trans_eq (size j hj)
    change 1/(Δ:ℝ)*((T.alive j).card:ℝ) ≤ 1
    rw [one_div,inv_mul_eq_div,div_le_one dn]
    exact_mod_cast sz
  have radii : (0:ℝ)≤(R j:ℝ) := by exact_mod_cast rp
  have nearCost (f) (hf : f ∈ S) (rad : dist (client j) (site f) ≤ 5*R') : cost ≤ 25*R'^2 := by
    apply (opened f hf).trans
    change dist (client j) (site f)^2 ≤ _
    have bound := pow_le_pow_left₀ dist_nonneg rad 2
    nlinarith only [bound]
  rcases backup with ⟨phys,alive⟩ | ⟨f,mem,close⟩
  · have one : y=1 := by
      change 1/(Δ:ℝ)*((T.alive j).card:ℝ)=1
      rw [alive,size j hj,one_div,inv_mul_cancel₀ dn.ne']
    obtain ⟨f,mem,rad⟩ := covered j hj phys
    have paid := nearCost f mem (by linarith)
    rw [one]
    linarith only [paid,mul_nonneg na v0]
  · have bound := nearCost f (full mem) (by linarith)
    have low : cost ≤ cap := by
      apply Finset.le_min'
      intro v hv
      rcases Finset.mem_insert.mp hv with eq | hv
      · exact eq ▸ bound
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
        exact opened z (full hz)
    have hi : cap ≤ 25*R'^2 := Finset.min'_le _ _ (Finset.mem_insert_self ..)
    nlinarith only [low,mul_nonneg na v0,mul_le_mul_of_nonneg_right hi y0]

#print axioms terminal_cost
end
end KMeansPhysicalCopies
