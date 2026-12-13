import PhysicalHistories
import PhysicalIncidence

/-! Marginals of the actual selected actions. The balanced law's raw
moments survive compression; conflict rejection can cost at most one
second-order term per possible blocker. -/
namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

private theorem rejected {T : Type*} [DecidableEq T] (i : T) (bad : T → Finset T) (raw : Finset T) :
    hit {i} raw ≤ flag (clean bad i raw) + ∑ j ∈ bad i, hit {i,j} raw := by
  have pos j : 0 ≤ hit {i,j} raw := by unfold hit; split <;> norm_num
  have sumNN := Finset.sum_nonneg (s:=bad i) fun j _ => pos j
  by_cases proposed : i ∈ raw
  · by_cases safe : Disjoint raw (bad i)
    · simpa only [hit,Finset.singleton_subset_iff,proposed,if_true,flag,clean,safe,and_self] using
        (le_add_of_nonneg_right sumNN : (1:ℚ) ≤ 1 + _)
    · obtain ⟨j,jr,jb⟩ := Finset.not_disjoint_iff.mp safe
      have h := Finset.single_le_sum (s:=bad i) (fun j _ => pos j) jb
      have pair : hit {i,j} raw=1 := if_pos (Finset.insert_subset proposed (Finset.singleton_subset_iff.mpr jr))
      rw [pair] at h
      simpa [hit,flag,clean,proposed,safe] using h
  · have z0 : hit {i} raw = 0 := if_neg (by simpa using proposed)
    have z1 : flag (clean bad i raw) = 0 := if_neg (fun h => proposed h.1)
    rw [z0,z1,zero_add]; exact sumNN

private theorem not_balanced (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (e : Action F Δ)
    (hu : e ∈ unbalanced A G B) : e.1 ∉ balanced A G := by
  obtain ⟨h,hh,mem⟩ := Finset.mem_biUnion.mp hu
  have nb := (Finset.mem_sdiff.mp hh).2
  split_ifs at mem
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem; exact nb
  · obtain rfl := Finset.mem_singleton.mp mem; exact nb

private theorem balance_bounds (A : Finset (Copy F Δ)) (G : Graph F Δ) (h : Copy F Δ)
    (hh : h ∈ balanced A G) (degree : ∀ i ∈ A, (inbound A G i).card=Δ)
    (b : Law (Finset (Copy F Δ))) (valid : IsLaw b) (p : ℚ)
    (mom : ∀ H ⊆ balanced A G, H.card ≤ 4 → mean b (hit H)= ∏ _i ∈ H, p) :
    p-(Δ:ℚ)^2*p^2 ≤ mean b (fun s => flag (h ∈ balanceSelect A G s)) ∧
    mean b (fun s => flag (h ∈ balanceSelect A G s)) ≤ p := by
  let bal := balanced A G
  let bad := conflicts bal (outgoing A G)
  have spec := conflict_spec bal (outgoing A G) h Δ (Finset.mem_filter.mp hh).2.le (by
    intro i hi
    apply (Finset.card_le_card ?_).trans (degree i (Finset.mem_filter.mp hi).1).le
    intro k hk
    obtain ⟨b',edge⟩ := (in_incoming ..).mp hk
    exact (in_inbound ..).mpr ⟨(Finset.mem_filter.mp b').1,(Finset.mem_filter.mp edge).2⟩)
  have pair (j) (hj : j ∈ bad h) : mean b (hit {h,j}) = p^2 := by
    have ne : h ≠ j := by rintro rfl; exact spec.2.1 hj
    have eq := mom {h,j} (Finset.insert_subset hh (Finset.singleton_subset_iff.mpr (spec.1 hj))) (by simp [ne])
    simpa [ne,pow_two] using eq
  have single : mean b (hit {h})=p := by
    simpa using mom {h} (Finset.singleton_subset_iff.mpr hh) (by simp)
  have matchRaw : (fun raw => flag (h ∈ balanceSelect A G raw)) = (fun raw => flag (clean bad h raw)) := by
    funext raw
    by_cases ok : clean bad h raw <;> simp [balanceSelect,bad,bal,hh,flag] at ok ⊢
  rw [matchRaw]
  have low := mean_mono b valid (fun raw => rejected h bad raw)
  rw [mean_add,mean_sum,single, Finset.sum_congr rfl pair] at low
  simp only [Finset.sum_const,nsmul_eq_mul] at low
  have count : ((bad h).card:ℚ) ≤ (Δ:ℚ)^2 := by exact_mod_cast spec.2.2
  constructor
  · linarith only [low,mul_le_mul_of_nonneg_right count (sq_nonneg p)]
  · rw [← single]
    apply mean_mono b valid
    intro raw
    by_cases hc : clean bad h raw
    · simp [hit,hc.1,flag,hc]
    · unfold hit; split <;> simp [flag,hc]

private theorem mean_zero {T : Type*} (L : Law T) : mean L (fun _ => 0)=0 := by
  simp [mean]

/-- The fair-coin unconditional marginal. Its signed deviation from p/2
is bounded uniformly in the heavy threshold and the number of copies. -/
theorem selected_marginal (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ : ℚ)
    (p0 : 0 ≤ p) (φ0 : 0 ≤ φ) (degree : ∀ i ∈ A, (inbound A G i).card=Δ)
    (b : Law (Finset (Copy F Δ))) (uLaw : Law (Finset (Action F Δ))) (valid : IsLaw b)
    (bm : ∀ H ⊆ balanced A G, H.card ≤ 4 → mean b (hit H)= ∏ _i ∈ H, p)
    (um : ∀ H ⊆ unbalanced A G B, H.card ≤ 4 → mean uLaw (hit H)= ∏ e ∈ H, triggerProb A G p φ e)
    (e : Action F Δ) (can : e ∈ possible A G B) :
    let marginal := mean (mixBranches b uLaw) (fun w => flag (e ∈ chosen A G B w))
    p/2-(Δ:ℚ)^2*p^2/2 ≤ marginal ∧ marginal ≤ p*(1+φ)/2 := by
  dsimp only
  rw [mix_mean]
  have boost := mul_nonneg p0 φ0
  rcases Finset.mem_union.mp can with ordinary | hu
  · obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp ordinary
    have nu : (h,none) ∉ unbalanced A G B := fun u' => not_balanced A G B (h,none) u' hh
    have un : (fun raw => flag ((h,none) ∈ chosen A G B (.inr raw))) = fun _ => 0 := by
      funext raw; simp [chosen,nu,flag]
    have bn : (fun raw => flag ((h,none) ∈ chosen A G B (.inl raw))) =
        fun raw => flag (h ∈ balanceSelect A G raw) := by
      funext raw
      simp [chosen]
    rw [un,mean_zero,bn]
    obtain ⟨low,high⟩ := balance_bounds A G h hh degree b valid p bm
    constructor <;> linarith
  · have nb := not_balanced A G B e hu
    have bn : (fun raw => flag (e ∈ chosen A G B (.inl raw))) = fun _ => 0 := by
      funext raw
      apply if_neg
      intro hx
      obtain ⟨h,bs,eq⟩ := Finset.mem_image.mp hx
      exact nb (eq ▸ (Finset.mem_filter.mp bs).1)
    have un : (fun raw => flag (e ∈ chosen A G B (.inr raw))) = hit {e} := by
      funext raw
      simp [chosen,hu,hit,flag]
    have pr := um {e} (Finset.singleton_subset_iff.mpr hu) (by simp)
    rw [un,bn,mean_zero,pr]
    simp only [Finset.prod_singleton,zero_add]
    have delta := mul_nonneg (sq_nonneg (Δ:ℚ)) (sq_nonneg p)
    unfold triggerProb; split_ifs <;> constructor <;> linarith


private theorem prob_upper (A : Finset (Copy F Δ)) (G : Graph F Δ) (p φ : ℚ)
    (e : Action F Δ) (p0 : 0 ≤ p) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1) :
    0 ≤ triggerProb A G p φ e ∧ triggerProb A G p φ e ≤ 2*p := by
  unfold triggerProb
  split_ifs
  · exact ⟨mul_nonneg p0 (by linarith),by linarith only [mul_le_mul_of_nonneg_left φ1 p0]⟩
  · exact ⟨p0,by linarith⟩

/-- Distinct selected actions have a second-order joint probability.
The constants use p before the fair-coin split. -/
theorem selected_pair (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ : ℚ)
    (p0 : 0 ≤ p) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1)
    (b : Law (Finset (Copy F Δ))) (uLaw : Law (Finset (Action F Δ))) (valid : IsLaw b)
    (bm : ∀ H ⊆ balanced A G, H.card ≤ 4 → mean b (hit H)= ∏ _i ∈ H, p)
    (um : ∀ H ⊆ unbalanced A G B, H.card ≤ 4 → mean uLaw (hit H)= ∏ e ∈ H, triggerProb A G p φ e)
    (e f : Action F Δ) (ne : e ≠ f) :
    mean (mixBranches b uLaw) (fun w => flag (e ∈ chosen A G B w ∧ f ∈ chosen A G B w)) ≤
      (5/2:ℚ)*p^2 := by
  rw [mix_mean]
  have bnd : mean b (fun raw => flag (e ∈ chosen A G B (.inl raw) ∧ f ∈ chosen A G B (.inl raw))) ≤ p^2 := by
    let Bset := (balanced A G).image (fun h => ((h,none):Action F Δ))
    by_cases ok : e ∈ Bset ∧ f ∈ Bset
    · obtain ⟨⟨h,hh,rfl⟩,⟨k,hk,rfl⟩⟩ := And.intro (Finset.mem_image.mp ok.1) (Finset.mem_image.mp ok.2)
      have hkne : h ≠ k := fun eq => ne (by rw [eq])
      have exactPair : mean b (hit {h,k})=p^2 := by
        simpa [hkne,pow_two] using bm {h,k}
          (Finset.insert_subset hh (Finset.singleton_subset_iff.mpr hk)) (by simp [hkne])
      rw [← exactPair]
      apply mean_mono b valid
      intro raw
      by_cases yes : (h,none) ∈ chosen A G B (.inl raw) ∧ (k,none) ∈ chosen A G B (.inl raw)
      · have included (x : Copy F Δ) (hx : (x,none) ∈ chosen A G B (.inl raw)) : x ∈ raw := by
          have selected : x ∈ balanceSelect A G raw := by simpa [chosen] using hx
          exact (Finset.mem_filter.mp selected).2.1
        have sub := Finset.insert_subset (included h yes.1) (Finset.singleton_subset_iff.mpr (included k yes.2))
        simp [yes,flag,hit,sub]
      · unfold hit; split <;> simp [flag,yes]
    · have empty : (fun raw => flag (e ∈ chosen A G B (.inl raw) ∧ f ∈ chosen A G B (.inl raw))) = fun _ => 0 := by
        funext raw
        apply if_neg
        intro both
        have sub : chosen A G B (.inl raw) ⊆ Bset := by
          intro v hv
          obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hh).1
        exact ok ⟨sub both.1,sub both.2⟩
      rw [empty,mean_zero]
      exact sq_nonneg p
  have ubnd : mean uLaw (fun raw => flag (e ∈ chosen A G B (.inr raw) ∧ f ∈ chosen A G B (.inr raw))) ≤ 4*p^2 := by
    by_cases ok : e ∈ unbalanced A G B ∧ f ∈ unbalanced A G B
    · have ex : (fun raw => flag (e ∈ chosen A G B (.inr raw) ∧ f ∈ chosen A G B (.inr raw))) = hit {e,f} := by
        funext raw; simp [chosen,ok.1,ok.2,hit,flag,Finset.insert_subset_iff]
      have eq := um {e,f} (Finset.insert_subset ok.1 (Finset.singleton_subset_iff.mpr ok.2)) (by simp [ne])
      simp only [Finset.prod_insert (Finset.notMem_singleton.mpr ne),Finset.prod_singleton] at eq
      rw [ex,eq]
      have pe := prob_upper A G p φ e p0 φ0 φ1
      have pf := prob_upper A G p φ f p0 φ0 φ1
      nlinarith only [mul_le_mul pe.2 pf.2 pf.1 (by positivity)]
    · have empty : (fun raw => flag (e ∈ chosen A G B (.inr raw) ∧ f ∈ chosen A G B (.inr raw))) = fun _ => 0 := by
        funext raw
        exact if_neg (fun h => ok ⟨(Finset.mem_inter.mp h.1).2,(Finset.mem_inter.mp h.2).2⟩)
      rw [empty,mean_zero]
      positivity
  linarith only [bnd,ubnd]

/-- The probability statements apply to the very rational law used by
the state-transition function, including after any reached history. -/
theorem actual_action_moments [SamplingOrder F] (A : Finset (Copy F Δ)) (G : Graph F Δ)
    (clock : Clock Δ) (good : admissible A G) :
    let L := (actionLaw A G clock good).atoms
    (∀ e ∈ possible A G clock.B,
      clock.p/2-(Δ:ℚ)^2*clock.p^2/2 ≤ mean L (fun w => flag (e ∈ chosen A G clock.B w)) ∧
      mean L (fun w => flag (e ∈ chosen A G clock.B w)) ≤ clock.p*(1+clock.φ)/2) ∧
    ∀ e f, e ≠ f → mean L (fun w => flag (e ∈ chosen A G clock.B w ∧ f ∈ chosen A G clock.B w)) ≤
      (5/2:ℚ)*clock.p^2 := by
  let z := orderedBranches A G clock
  have vb := z.property.1
  have vu := z.property.2.1
  have mb := z.property.2.2.2.2.1
  have mu := z.property.2.2.2.2.2
  exact ⟨selected_marginal A G clock.B clock.p clock.φ clock.nonnegative clock.boost.1
      (fun i hi => (good i hi).1) z.val.1 z.val.2 vb mb mu,
    selected_pair A G clock.B clock.p clock.φ clock.nonnegative clock.boost.1 clock.boost.2
      z.val.1 z.val.2 vb mb mu⟩

#print axioms actual_action_moments

#print axioms selected_marginal
end
end KMeansPhysicalCopies
