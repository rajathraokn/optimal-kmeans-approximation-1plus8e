import LPRawCosts
import FarPrices
namespace KMeansLP
open KMeansHistory KMeansLinkedGrid KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces
noncomputable section

theorem far_lp_estimate {X : Type*} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ)
    (W : Assignment (fun (j:C) (i:G) => d j i) k) (h : ℚ) (hp : 0<h) (P : Parameters Δ h)
    (separated : ∀ i j,d i j=0 → i=j) (hard : ¬(C ⊆ G ∧ C.card≤k))
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j) (tri : ∀ i j k,d i j≤d i k+d j k) :
    let B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ
    let y := fun p : KMeansNearestPieces.Label X => heft p.2
    ∀ j ∈ C,∀ s ∈ B.reps,B.floorCost s≤B.floorCost j → (d s j)^2≤4*P.M^2*B.floorCost j →
      P.T^2*B.floorCost j<(farScale B d y s)^2 →
      farEstimate B d y j s P.γ (1-1/(P.δ*P.M))≤(1+h/4)*B.floorCost j :=
  by
    dsimp only
    intro j hj s hs low rep far
    have cn := hard_nonempty C G k hard
    obtain ⟨opened, one, _⟩ := opening_data d C G k W cn
    have fpos := (floor_init d C G k W h hp separated hard).1
    have dpos : 0 < P.δ := P.delta.1
    have dle : P.δ ≤ 1/4 := P.delta.2
    have pm : 0 < P.M := lt_of_lt_of_le (div_pos (by norm_num) P.delta.1) P.length.1
    have pt : 0 < P.T := lt_of_lt_of_le (by positivity) P.length.2
    obtain ⟨geo, _, _, positive, client, reps, _, _⟩ := construct_with_geometry C G d (extendZero G W.opening)
      (lpFloor d C G k W h) P.M P.δ P.γ (fun i hi => (opened i hi).1) one fpos.le diag sym nn tri dpos
      (by linarith) pm
    set B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ with hB
    set y := fun p : KMeansNearestPieces.Label X => heft p.2 with hy
    have yn : ∀ p ∈ B.facilities, 0 ≤ y p := fun p hp => (positive p hp).le
    have sC : s ∈ C := geo.reps_in hs
    obtain ⟨unitj, costj, _⟩ := client j hj
    obtain ⟨units, costs, _⟩ := client s sC
    obtain ⟨owns, _, defnn, _⟩ := reps s hs
    have p0pos : 0 < 1-1/(P.δ*P.M) := P.mass
    have dm : 0 < P.δ*P.M := mul_pos dpos pm
    have p0le : 1-1/(P.δ*P.M) ≤ 1 := by
      have : 0 < 1/(P.δ*P.M) := by positivity
      linarith
    have K1 : 1 ≤ 1/(1-1/(P.δ*P.M)) := by rw [le_div_iff₀ p0pos]; linarith
    have Tlow : 8*P.M/P.δ ≤ P.T := P.length.2
    have hb : 2*P.M/P.T ≤ P.δ/4 := by
      rw [div_le_iff₀ pt]
      have := (div_le_iff₀ dpos).mp Tlow
      nlinarith
    have hbn : 0 ≤ 2*P.M/P.T := by positivity
    have den : 0 < 1-2*P.M/P.T-P.δ := by linarith
    have ha : 2*P.M/(P.δ*P.T) ≤ 1/4 := by
      rw [div_le_iff₀ (mul_pos dpos pt)]
      have := (div_le_iff₀ dpos).mp Tlow
      nlinarith
    have small : 2*P.M/(P.δ*P.T) < 1 := by linarith
    obtain ⟨fc1, fc2⟩ := far_comparison C d P.M P.T P.δ B geo s j hs y pm pt dpos (by linarith) small nn sym tri yn
      (by rw [units, unitj]) rfl owns rep far
    have radius_le : ∀ t ∈ B.reps, ∀ i ∈ B.bundle t, s ≠ t → d j s ≤ 2*P.M/P.T*d s t →
        (unitRadius (B.bundle t) d j)^2 ≤ (1+2*P.δ/(1-2*P.M/P.T-P.δ))^2*(d j i.1)^2 := by
      intro t ht i hi tne close
      unfold unitRadius
      have mem := Finset.max'_mem (insert 0 ((B.bundle t).image (fun p => d j p.1))) (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.mp mem with z | im
      · rw [z, zero_pow two_ne_zero]
        positivity
      · obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp im
        rw [← hval]
        exact transport_pieces B d P.δ (2*P.M/P.T) s t j hs tne dpos.le den close nn sym tri rfl i v hi hv
    have transport : ∀ t ∈ B.reps, ∀ i ∈ pieces (outside B.unit B.owner s) B.owner (some t),
        (unitRadius (B.bundle t) d j)^2 ≤
          max (1/(1-1/(P.δ*P.M))) ((1+2*P.δ/(1-2*P.M/P.T-P.δ))^2) * (d j i.1)^2 := by
      intro t ht i hi
      obtain ⟨hiout, hown⟩ := Finset.mem_filter.mp hi
      obtain ⟨hiunit, hne⟩ := Finset.mem_filter.mp hiout
      have tne : s ≠ t := fun e => hne (by rw [hown, e])
      have ibundle : i ∈ B.bundle t := by
        rw [← (reps t ht).1]
        exact Finset.mem_filter.mpr ⟨geo.units_in s hiunit, hown⟩
      have dpos' : 0 < deficit B.unit B.owner y s :=
        outside_positive B s i y hiout (fun p hp => positive p (geo.units_in s hp))
      have fs : farScale B d y s = KMeansConcreteBundles.other B.reps d s := by
        unfold farScale
        rw [ite_eq_right dpos'.ne']
      have many : (B.reps.erase s).Nonempty := ⟨t, Finset.mem_erase.mpr ⟨tne.symm, ht⟩⟩
      have ost : KMeansConcreteBundles.other B.reps d s ≤ d s t := (KMeansConcreteBundles.closest B.reps d s many).2 t ht tne.symm
      have close : d j s ≤ 2*P.M/P.T*d s t := by
        rw [fs] at fc2
        exact fc2.trans (mul_le_mul_of_nonneg_left ost hbn)
      exact (radius_le t ht i ibundle tne close).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have gn : 0 ≤ P.γ := P.boost.1.le
    have fj : 0 ≤ B.floorCost j := fpos.le.trans (le_max_right _ _)
    have extra : P.γ * deficit B.unit B.owner y s * (unitRadius (B.bundle (nearestOther B.reps d s)) d j)^2 ≤
        P.γ * (((1+2*P.M/P.T+P.δ)/P.δ)^2 * B.floorCost j) := by
      by_cases dz : deficit B.unit B.owner y s = 0
      · rw [dz, mul_zero, zero_mul]
        positivity
      · have ne : (outside B.unit B.owner s).Nonempty := by
          by_contra empty
          apply dz
          unfold deficit
          rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.sum_empty]
        obtain ⟨p, hp⟩ := ne
        obtain ⟨many, _⟩ := outside_gap B d P.δ s p rfl owns hp
        have fs : farScale B d y s = KMeansConcreteBundles.other B.reps d s := by
          unfold farScale
          rw [ite_eq_right dz]
        rw [fs] at fc2
        obtain ⟨ht, tne, dst⟩ := nearest_other B.reps d s many
        have o : 0 ≤ KMeansConcreteBundles.other B.reps d s := dst ▸ nn s _
        have er : unitRadius (B.bundle (nearestOther B.reps d s)) d j ≤
            (1+2*P.M/P.T+P.δ) * KMeansConcreteBundles.other B.reps d s := by
          unfold unitRadius
          apply Finset.max'_le
          intro b hb'
          rcases Finset.mem_insert.mp hb' with z | im
          · rw [z]
            exact mul_nonneg (by linarith) o
          · obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp im
            rw [← hval]
            have c := bundle_close B d P.δ s (nearestOther B.reps d s) hs (Ne.symm tne) dpos.le sym rfl v hv
            rw [dst] at c
            have t1 := tri j v.1 s
            have t2 := tri v.1 s (nearestOther B.reps d s)
            have t3 := sym v.1 (nearestOther B.reps d s)
            rw [dst] at t2
            nlinarith
        have bill := deficit_bill B d P.δ s y dpos.le nn (fun p hp => yn p (geo.units_in s hp)) rfl owns
        have cs : ∑ p ∈ B.unit s, y p * (d s p.1)^2 = B.cost s := by
          rw [← costs]
          exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
        have cf : B.cost s ≤ B.floorCost s := le_max_left _ _
        have rn : 0 ≤ unitRadius (B.bundle (nearestOther B.reps d s)) d j := radius_pos _ _ _
        have sq : (unitRadius (B.bundle (nearestOther B.reps d s)) d j)^2 ≤
            ((1+2*P.M/P.T+P.δ) * KMeansConcreteBundles.other B.reps d s)^2 := pow_le_pow_left₀ rn er 2
        have key : deficit B.unit B.owner y s * (unitRadius (B.bundle (nearestOther B.reps d s)) d j)^2 ≤
            ((1+2*P.M/P.T+P.δ)/P.δ)^2 * B.floorCost j := by
          calc deficit B.unit B.owner y s * (unitRadius (B.bundle (nearestOther B.reps d s)) d j)^2
              ≤ deficit B.unit B.owner y s * ((1+2*P.M/P.T+P.δ) * KMeansConcreteBundles.other B.reps d s)^2 :=
                mul_le_mul_of_nonneg_left sq defnn
            _ = ((1+2*P.M/P.T+P.δ)/P.δ)^2 *
                (deficit B.unit B.owner y s * (P.δ * KMeansConcreteBundles.other B.reps d s)^2) := by
                field_simp
            _ ≤ ((1+2*P.M/P.T+P.δ)/P.δ)^2 * B.floorCost j :=
                mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        calc P.γ * deficit B.unit B.owner y s * (unitRadius (B.bundle (nearestOther B.reps d s)) d j)^2
            = P.γ * (deficit B.unit B.owner y s * (unitRadius (B.bundle (nearestOther B.reps d s)) d j)^2) := by
              ring
          _ ≤ P.γ * (((1+2*P.M/P.T+P.δ)/P.δ)^2 * B.floorCost j) := mul_le_mul_of_nonneg_left key gn
    letI : LinearOrder (KMeansNearestPieces.Label X) := labelOrder
    have fch := far_charge B.facilities B.reps B.unit B.owner y (fun p => (d j p.1)^2)
      (fun t => (unitRadius (B.bundle t) d j)^2) (nearestOther B.reps d) s hs P.γ
      (1/(1-1/(P.δ*P.M))) (max (1/(1-1/(P.δ*P.M))) ((1+2*P.δ/(1-2*P.M/P.T-P.δ))^2))
      (K1.trans (le_max_left _ _)) (le_max_left _ _) yn (fun _ _ => sq_nonneg _) (geo.units_in s)
      (fun i _ => geo.maps i) (geo.bundle_in s hs) transport
    have lhs : farEstimate B d y j s P.γ (1-1/(P.δ*P.M)) ≤
        max (1/(1-1/(P.δ*P.M))) ((1+2*P.δ/(1-2*P.M/P.T-P.δ))^2) * (∑ i ∈ B.unit s, y i * (d j i.1)^2) +
          P.γ * deficit B.unit B.owner y s * (unitRadius (B.bundle (nearestOther B.reps d s)) d j)^2 := by
      unfold farEstimate
      dsimp only at fch ⊢
      convert fch using 6
    have fb := P.far_bound
    dsimp only at fb
    have cj : B.cost j ≤ B.floorCost j := le_max_left _ _
    have cjs : ∑ p ∈ B.unit j, y p * (d j p.1)^2 = B.cost j := by
      rw [← costj]
      exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
    have Bfn : 0 ≤ max (1/(1-1/(P.δ*P.M))) ((1+2*P.δ/(1-2*P.M/P.T-P.δ))^2) :=
      le_trans zero_le_one (K1.trans (le_max_left _ _))
    have main : max (1/(1-1/(P.δ*P.M))) ((1+2*P.δ/(1-2*P.M/P.T-P.δ))^2) * (∑ i ∈ B.unit s, y i * (d j i.1)^2) ≤
        max (1/(1-1/(P.δ*P.M))) ((1+2*P.δ/(1-2*P.M/P.T-P.δ))^2) *
          ((1 + 2 * P.M / (P.δ * P.T)) / (1 - 2 * P.M / (P.δ * P.T))) ^ 2 * B.floorCost j := by
      calc max (1/(1-1/(P.δ*P.M))) ((1+2*P.δ/(1-2*P.M/P.T-P.δ))^2) * (∑ i ∈ B.unit s, y i * (d j i.1)^2)
          ≤ max (1/(1-1/(P.δ*P.M))) ((1+2*P.δ/(1-2*P.M/P.T-P.δ))^2) *
            (((1 + 2 * P.M / (P.δ * P.T)) / (1 - 2 * P.M / (P.δ * P.T))) ^ 2 *
              ∑ p ∈ B.unit j, y p * (d j p.1)^2) := mul_le_mul_of_nonneg_left fc1 Bfn
        _ = max (1/(1-1/(P.δ*P.M))) ((1+2*P.δ/(1-2*P.M/P.T-P.δ))^2) *
            ((1 + 2 * P.M / (P.δ * P.T)) / (1 - 2 * P.M / (P.δ * P.T))) ^ 2 * B.cost j := by
          rw [cjs]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left cj (mul_nonneg Bfn (sq_nonneg _))
    have c2 : 0 ≤ P.γ * (((1+2*P.M/P.T+P.δ)/P.δ)^2 * B.floorCost j) := by positivity
    have fin := mul_le_mul_of_nonneg_right fb fj
    have arith : ∀ (E S Bf A2 Fj g C2 dR h' : ℚ), E ≤ Bf*S + dR → Bf*S ≤ Bf*A2*Fj → dR ≤ g*(C2*Fj) →
        0 ≤ g*(C2*Fj) → (Bf*A2 + 4*g*C2)*Fj ≤ h'*Fj → E ≤ h'*Fj := by
      intro E S Bf A2 Fj g C2 dR h' h1 h2 h3 h4 h5
      linarith
    exact arith _ _ _ _ _ _ _ _ _ lhs main extra c2 fin
#print axioms far_lp_estimate
end
end KMeansLP
