import PenaltyCosts
import LPRawCosts
namespace KMeansLP
open KMeansHistory KMeansLinkedGrid KMeansGridPrecision KMeansGridInput KMeansStarPlan KMeansPieces
noncomputable section
local instance {X : Type} [LinearOrder X] : LinearOrder (KMeansNearestPieces.Label X) := labelOrder

theorem near_lp_estimate {X : Type} [LinearOrder X] (d : X → X → ℚ) (C G : Finset X) (k Δ : ℕ) (dp : 0<Δ)
    (W : Assignment (fun (j:C) (i:G) => d j i) k) (h : ℚ) (hp : 0<h) (P : Parameters Δ h)
    (separated : ∀ i j,d i j=0 → i=j) (hard : ¬(C ⊆ G ∧ C.card≤k))
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j) (tri : ∀ i j k,d i j≤d i k+d j k) :
    let B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ
    let y := fun p : KMeansNearestPieces.Label X => heft p.2
    let q := fun i => (Δ:ℚ)*wt B.unit B.owner y P.γ i
    ∀ j ∈ C,
      let obj : RawObjective (KMeansStarPlan.Id (KMeansNearestPieces.Label X) X) X := nearObjective (B.unit j) B.facilities B.reps B.unit B.owner y
        (fun p : KMeansNearestPieces.Label X => (d j p.1)^2) (1/(Δ:ℚ)) (1-1/(P.δ*P.M)) ((2*P.M+(1+P.δ)*P.T)^2*B.floorCost j) P.ν
      obj.charge (fun _ => q)+obj.noise q≤(1+h/4)*B.floorCost j :=
  by
    dsimp only
    intro j hj
    have cn := hard_nonempty C G k hard
    obtain ⟨opened, one, _⟩ := opening_data d C G k W cn
    have fpos := (floor_init d C G k W h hp separated hard).1
    have dpos : 0 < P.δ := P.delta.1
    have dle : P.δ ≤ 1/4 := P.delta.2
    have pm : 0 < P.M := lt_of_lt_of_le (div_pos (by norm_num) P.delta.1) P.length.1
    obtain ⟨geo, _, _, positive, client, reps, _, _⟩ := construct_with_geometry C G d (extendZero G W.opening)
      (lpFloor d C G k W h) P.M P.δ P.γ (fun i hi => (opened i hi).1) one fpos.le diag sym nn tri dpos
      (by linarith) pm
    set B := prepare C G d (extendZero G W.opening) (lpFloor d C G k W h) P.M P.δ with hB
    set y := fun p : KMeansNearestPieces.Label X => heft p.2 with hy
    have yn : ∀ p ∈ B.facilities, 0 ≤ y p := fun p hp => (positive p hp).le
    obtain ⟨unitj, costj, _⟩ := client j hj
    have p0pos : 0 < 1-1/(P.δ*P.M) := P.mass
    have dm8 : 8 ≤ P.δ*P.M := by
      have := (div_le_iff₀ dpos).mp P.length.1
      linarith
    have inv1 : 1/(P.δ*P.M)^2 ≤ 1/(P.δ*P.M) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have inv2 : 1/(P.δ*P.M) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have dfacts : ∀ s ∈ B.reps, 0 ≤ deficit B.unit B.owner y s ∧ deficit B.unit B.owner y s ≤ 1 :=
      fun s hs => ⟨(reps s hs).2.2.1, by linarith [(reps s hs).2.2.2]⟩
    have bundle : ∀ s ∈ B.reps, pieceMass B.facilities B.owner y (some s) = 1 - deficit B.unit B.owner y s := by
      intro s hs
      unfold pieceMass
      rw [(reps s hs).1, (reps s hs).2.1]
      ring
    have lower : ∀ s ∈ B.reps, 1-1/(P.δ*P.M) ≤ pieceMass B.facilities B.owner y (some s) := by
      intro s hs
      rw [bundle s hs]
      linarith [(reps s hs).2.2.2]
    obtain ⟨U0, U1, wn, wsum, _⟩ := near_overlap (B.unit j) B.facilities B.reps B.owner y
      (deficit B.unit B.owner y) (1-1/(P.δ*P.M)) p0pos (geo.units_in j) yn (fun i _ => geo.maps i) unitj bundle lower
    have dq : (Δ:ℚ) ≠ 0 := by exact_mod_cast dp.ne'
    have lin : ∑ i ∈ pieces (B.unit j) B.owner none, 1/(Δ:ℚ) * (d j i.1)^2 * ((Δ:ℚ) * wt B.unit B.owner y P.γ (Id.direct i))
        = ∑ i ∈ pieces (B.unit j) B.owner none, y i * (d j i.1)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [wt]
      field_simp
    have dsum : ∑ x ∈ Finset.map directLabel (pieces (B.unit j) B.owner none), (Δ:ℚ) * wt B.unit B.owner y P.γ x
        = (Δ:ℚ) * pieceMass (B.unit j) B.owner y none := by
      rw [Finset.sum_map, pieceMass, Finset.mul_sum]
      rfl
    have tsum := fun t (ht : t ∈ B.reps) =>
      target_units B.facilities B.reps B.unit B.owner y P.γ Δ t ht (fun t _ => geo.units_in t) (fun i _ => geo.maps i)
    dsimp only at tsum
    have e1 : ∀ x : ℚ, 1/(Δ:ℚ) * ((Δ:ℚ)*x) = x := fun x => by field_simp
    have e2 : ∀ x : ℚ, (1/(Δ:ℚ))^2 * ((Δ:ℚ)*x) = 1/(Δ:ℚ) * x := fun x => by field_simp
    simp only [nearObjective, RawObjective.charge, RawObjective.noise, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, sorted_sum, List.map_nil, List.sum_nil, add_zero]
    rw [lin, dsum]
    simp (disch := assumption) only [tsum]
    simp only [e1, e2]
    have hK1 : 1 ≤ 1/(1-1/(P.δ*P.M)) := by
      rw [le_div_iff₀ p0pos]
      have : 0 < 1/(P.δ*P.M) := by positivity
      linarith
    have hK0 : 0 ≤ 1/(1-1/(P.δ*P.M)) := by linarith
    have hgn : 0 ≤ 1/(Δ:ℚ) := by positivity
    have hgma : 0 ≤ P.γ := P.boost.1.le
    obtain ⟨hn, low, high⟩ := P.smooth
    have var := P.variance
    dsimp only at var
    have NPU := KMeansPlannedEstimator.near_planned_upper B.reps (overlap (B.unit j) B.facilities B.owner y)
      (deficit B.unit B.owner y)
      (fun t => P.γ^2*(deficit B.unit B.owner y t)^2 + 1/(Δ:ℚ)*(1+P.γ)*deficit B.unit B.owner y t)
      (1/(Δ:ℚ)) P.γ (1/(1-1/(P.δ*P.M))) (1/(Δ:ℚ) * pieceMass (B.unit j) B.owner y none)
      (pieceMass (B.unit j) B.owner y none) P.σ P.ν hgn hgma wn wsum dfacts U1 le_rfl (fun s _ => le_rfl)
      var hn low high
    have e_sum : (∑ x ∈ B.reps, (2 * P.M + (1 + P.δ) * P.T) ^ 2 * B.floorCost j *
        (2 * (1 / (1 - 1 / (P.δ * P.M))) * overlap (B.unit j) B.facilities B.owner y x) / (4 * P.ν) *
        ((1 + P.γ) * deficit B.unit B.owner y x - deficit B.unit B.owner y x) ^ 2) +
      (∑ x ∈ B.reps, (2 * P.M + (1 + P.δ) * P.T) ^ 2 * B.floorCost j *
        (2 * (1 / (1 - 1 / (P.δ * P.M))) * overlap (B.unit j) B.facilities B.owner y x) / (4 * P.ν) *
        (1 / (Δ:ℚ) * ((1 + P.γ) * deficit B.unit B.owner y x))) =
      (2 * P.M + (1 + P.δ) * P.T) ^ 2 * B.floorCost j * 2 * (1 / (1 - 1 / (P.δ * P.M))) / (4 * P.ν) *
        ∑ s ∈ B.reps, overlap (B.unit j) B.facilities B.owner y s *
          (P.γ^2*(deficit B.unit B.owner y s)^2 + 1/(Δ:ℚ)*(1+P.γ)*deficit B.unit B.owner y s) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    letI dl : DecidableEq (KMeansNearestPieces.Label X) := fun a b => LinearOrder.toDecidableEq a b
    have lincost : ∑ x ∈ pieces (B.unit j) B.owner none, y x * d j x.1 ^ 2 +
        1/(1-1/(P.δ*P.M)) * ∑ x ∈ B.unit j \ pieces (B.unit j) B.owner none, y x * d j x.1 ^ 2 ≤
        1/(1-1/(P.δ*P.M)) * ∑ x ∈ B.unit j, y x * d j x.1 ^ 2 := by
      have sub : pieces (B.unit j) B.owner none ⊆ B.unit j := Finset.filter_subset _ _
      have part := Finset.sum_sdiff sub (f := fun x => y x * d j x.1 ^ 2)
      have un : 0 ≤ ∑ x ∈ pieces (B.unit j) B.owner none, y x * d j x.1 ^ 2 :=
        Finset.sum_nonneg (fun x hx => mul_nonneg (yn x (geo.units_in j (sub hx))) (sq_nonneg _))
      have m := mul_le_mul_of_nonneg_right hK1 un
      rw [← part, mul_add]
      linarith
    have cst : ∑ x ∈ B.unit j, y x * d j x.1 ^ 2 = B.cost j := by
      rw [← costj]
      exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
    have cj : B.cost j ≤ B.floorCost j := le_max_left _ _
    have fj : 0 ≤ B.floorCost j := fpos.le.trans (le_max_right _ _)
    have NB := P.near_bound
    have Ln : 0 ≤ (2 * P.M + (1 + P.δ) * P.T) ^ 2 * B.floorCost j := by positivity
    have arith : ∀ (S1 S2 A K L R g ν U Z σ Fj hh T1 T2 : ℚ),
        T1 + T2 = L*2*K/(4*ν)*Z → S2 + K*S1 ≤ K*A → A ≤ Fj → 0 ≤ K → 0 ≤ Fj → L = R*Fj → 0 ≤ L →
        (2*(g*U) + 2*K*Z + g*K)/(4*ν) + ν ≤ (5/4)*σ → K + (5/4)*R*σ ≤ 1 + hh/4 →
        K*S1 + L*(g*K/(4*ν)+ν) + S2 + (L*2/(4*ν)*(U-U)^2 + T1) + (L*2/(4*ν)*(g*U) + T2) ≤ (1+hh/4)*Fj := by
      intro S1 S2 A K L R g ν U Z σ Fj hh T1 T2 hsum hlin hA hK hF hLR hL hNPU hNB
      have id : L*(g*K/(4*ν)+ν) + L*2/(4*ν)*(g*U) + L*2*K/(4*ν)*Z = L*((2*(g*U)+2*K*Z+g*K)/(4*ν)+ν) := by
        ring
      have m1 := mul_le_mul_of_nonneg_left hNPU hL
      have m2 := mul_le_mul_of_nonneg_left hA hK
      have m3 := mul_le_mul_of_nonneg_right hNB hF
      have e3 : L*((5/4)*σ) = (5/4)*R*σ*Fj := by rw [hLR]; ring
      linarith
    exact arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e_sum lincost ((le_of_eq cst).trans cj) hK0 fj rfl Ln NPU NB
#print axioms near_lp_estimate
end
end KMeansLP
