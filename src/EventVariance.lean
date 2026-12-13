import EventMean
import CountTail

namespace KMeansPhysicalCopies
open KMeansHistory KMeansCountLaw KMeansOpeningCount
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} [Fintype F] {Δ : ℕ}

theorem variance_score (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ : ℚ)
    (dp : 0<Δ) (B1 : 1≤B) (p0 : 0≤p) (φ0 : 0≤φ) (φ1 : φ≤1) (legal : p*(1+φ)≤1)
    (deg : ∀ i ∈ A, (inbound A G i).card=Δ) :
    let g : ℝ := 1/Δ
    let U := unbalanced A G B
    let q := fun e => (triggerProb A G p φ e:ℝ)
    let Z := score unitCharge (chunkMass A G) (overlap g (chunk A G))
    avg q (fun s => (Z s)^2) U.toList ∅ - (avg q Z U.toList ∅)^2 ≤
      8*(p:ℝ)*Δ^2*((B:ℝ)+2)*(imbalance A G:ℝ)/g := by
  let g : ℝ := 1/Δ
  let U := unbalanced A G B
  let q := fun e => (triggerProb A G p φ e:ℝ)
  let a := fun e => if e ∈ U then unitCharge e else 0
  let masked := maskedOut A G B
  let Z := score unitCharge (chunkMass A G) (overlap g (chunk A G))
  let Z' := score a (fun e => g*(masked e).card) (overlap g masked)
  have ch e (he : e ∈ U) : g*((masked e).card:ℝ)=chunkMass A G e := by
    change e ∈ unbalanced A G B at he
    simp [g,masked,maskedOut,he,chunkMass,div_eq_inv_mul]
  have equal s (sub : s ⊆ U) : Z s=Z' s := by
    dsimp only [Z,Z',score]
    have lin := Finset.sum_congr (s₁:=s) rfl (fun e he =>
      show unitCharge e-chunkMass A G e = a e-g*(masked e).card by rw [ch e (sub he)]; simp [a,sub he])
    have quad := Finset.sum_congr (s₁:=s) rfl (fun e he =>
      Finset.sum_congr (s₁:=s) rfl (fun f hf => (overlap_mask A G B g e f (sub he) (sub hf)).symm))
    rw [lin,quad]
  have pn : (0:ℝ)≤p := by exact_mod_cast p0
  have Bn : 0≤(B:ℝ) := by exact_mod_cast ((by norm_num : (0:ℚ)≤1).trans B1)
  have up : p ≤ p*(1+φ) := by nlinarith only [mul_nonneg p0 φ0]
  have top : p*(1+φ) ≤ 2*p := by nlinarith only [mul_le_mul_of_nonneg_left φ1 p0]
  have bounds e : 0≤q e ∧ q e≤1 ∧ q e≤2*(p:ℝ) := by
    dsimp only [q,triggerProb]
    split
    · exact ⟨by exact_mod_cast p0.trans up,by exact_mod_cast legal,by exact_mod_cast top⟩
    · exact ⟨pn,by exact_mod_cast up.trans legal,by linarith⟩
  have an e : 0≤a e := by dsimp [a,unitCharge]; split_ifs <;> norm_num
  have cap e : a e + g*(masked e).card ≤ (B:ℝ)+2 := by
    by_cases h : e ∈ U
    · simp only [a,h,ite_true,ch e h]; exact event_charge_cap A G B dp B1 e h
    · have h' : e ∉ unbalanced A G B := h
      simpa only [a,masked,maskedOut,h,h',ite_false,Finset.card_empty,Nat.cast_zero,mul_zero,add_zero] using
        (show 0≤(B:ℝ)+2 by linarith)
  have total : (U.toList.map (fun e => a e+g*(masked e).card)).sum ≤ 4*(imbalance A G:ℝ)/g := by
    rw [Finset.sum_map_toList,Finset.sum_congr rfl (fun e he =>
      show a e+g*(masked e).card = unitCharge e + chunkMass A G e by rw [ch e he]; simp [a,he])]
    have same : 4*(imbalance A G:ℝ)/g = 4*Δ*(imbalance A G:ℝ) := by simp [g,div_eq_mul_inv]; ring
    rw [same]
    exact event_weight_sum A G B dp deg
  have var := count_variance masked q a U.toList Δ g p B (imbalance A G)
    (by dsimp [g]; positivity) dp (fun e => ⟨(bounds e).1,(bounds e).2.1⟩)
    (fun e => (bounds e).2.2) pn Bn an cap total (masked_degree A G B deg)
  have eq := avg_congr_on q U Z Z' equal U.toList (fun _ => Finset.mem_toList.mp) ∅ (Finset.empty_subset _)
  have square := avg_congr_on q U (fun s => (Z s)^2) (fun s => (Z' s)^2)
    (fun s hs => congrArg (·^2) (equal s hs)) U.toList (fun _ => Finset.mem_toList.mp) ∅ (Finset.empty_subset _)
  change avg q (fun s => (Z s)^2) U.toList ∅ - (avg q Z U.toList ∅)^2 ≤ _
  rw [square,eq]
  exact var

/-- On the large-imbalance branch, the *compressed* physical trigger
law satisfies the one-round bound in equation (28). -/
theorem large_imbalance_tail (A : Finset (Copy F Δ)) (G : Graph F Δ) (p φ b l : ℚ)
    (dp : 0<Δ) (pp : 0<p) (fp : 0<φ) (f1 : φ≤1) (bp : 0<b) (lp : 0<l)
    (clock : p*(Δ:ℚ)=2*l) (legal : p*(1+φ)≤1) (small : 8*p*(Δ:ℚ)^2 ≤ φ)
    (deg : ∀ i ∈ A, (inbound A G i).card=Δ) (large : 1≤b*imbalance A G)
    (lst : KMeansSupport.Law (Finset (Action F Δ))) (ok : KMeansSupport.IsLaw lst)
    (mom : ∀ H ⊆ unbalanced A G (heavyThreshold b A G), H.card≤4 →
      KMeansSupport.mean lst (KMeansSupport.hit H)=∏ e ∈ H,triggerProb A G p φ e) :
    let P : KMeansHistory.Law (Finset (Action F Δ)) := ⟨lst,ok.1,ok.2⟩
    let U := unbalanced A G (heavyThreshold b A G)
    let g : ℝ := 1/Δ
    let Z := score unitCharge (chunkMass A G) (overlap g (chunk A G))
    expect P (fun s => if 0<Z (U ∩ s) then 1 else 0) ≤ 48*(Δ:ℝ)^4*b/((l:ℝ)*φ^2) := by
  let D := imbalance A G
  let B := heavyThreshold b A G
  have b1 : 1≤B := le_max_left ..
  have Deq : B=b*D := max_eq_right large
  have dpos : (0:ℚ)<D := by
    by_contra! h
    have low : (1:ℚ)≤b*D := large
    linarith only [low,mul_nonpos_of_nonneg_of_nonpos bp.le h]
  have Ppos : (0:ℝ)<p := by exact_mod_cast pp
  have Fpos : (0:ℝ)<φ := by exact_mod_cast fp
  have Dpos : (0:ℝ)<D := by exact_mod_cast dpos
  have dR : (0:ℝ)<Δ := by exact_mod_cast dp
  have lR : (0:ℝ)<l := by exact_mod_cast lp
  have pval : (p:ℝ)=2*l/Δ := by
    apply (eq_div_iff dR.ne').mpr
    exact_mod_cast clock
  have z := compressed_tail (unbalanced A G B) lst ok (triggerProb A G p φ) unitCharge (chunkMass A G)
    (overlap (1/(Δ:ℝ)) (chunk A G)) ((p:ℝ)*φ*D/2)
    (8*(p:ℝ)*Δ^2*((B:ℝ)+2)*(D:ℝ)/(1/(Δ:ℝ))) mom (by positivity)
    (by convert negative_score A G B p φ dp pp.le fp.le f1 small deg using 1; ring)
    (variance_score A G B p φ dp b1 pp.le fp.le f1 legal deg)
  apply z.trans
  rw [Deq,Rat.cast_mul,pval]
  exact count_tail_constant Δ l φ D b dR lR Fpos Dpos (by exact_mod_cast large)

#print axioms large_imbalance_tail
end
end KMeansPhysicalCopies
