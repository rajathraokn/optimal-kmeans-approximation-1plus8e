import RoundingLaws

/-! Target survival after conflict filtering of a finite rational branch
law. Only degree-one and degree-two raw moments enter the proof. -/
namespace KMeansRounding
open KMeansSupport
open scoped BigOperators Classical
noncomputable section

def flag (P : Prop) : ℚ := if P then 1 else 0
private theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

def clean (bad : X → Finset X) (i : X) (s : Finset X) :=
  i ∈ s ∧ Disjoint s (bad i)

/-- The selected witnesses for a single target are disjoint whenever all
other incoming proposals are included among a witness's blockers. -/
private theorem clean_count (I : Finset X) (bad : X → Finset X) (erase : Finset X → Prop)
    (blocks : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → j ∈ bad i)
    (sufficient : ∀ s i, i ∈ I → clean bad i s → erase s) (s : Finset X) :
    ∑ i ∈ I, flag (clean bad i s) ≤ flag (erase s) := by
  by_cases any : ∃ i ∈ I, clean bad i s
  · obtain ⟨i,hi,ok⟩ := any
    rw [Finset.sum_eq_single_of_mem i hi]; simp [flag,ok,sufficient s i hi ok]
    intro j hj ne
    have no : ¬ clean bad j s := fun hit => Finset.disjoint_left.mp ok.2 hit.1 (blocks i hi j hj ne)
    simp [flag,no]
  · have zero j (hj : j ∈ I) : flag (clean bad j s)=0 := by
      exact if_neg (fun h => any ⟨j,hj,h⟩)
    rw [Finset.sum_congr rfl zero,Finset.sum_const_zero]; exact flag_nonneg _

private theorem losses (i : X) (bad : X → Finset X) (s : Finset X) :
    hit {i} s ≤ flag (clean bad i s)+∑ j ∈ bad i, hit {i,j} s := by
  have pos j : 0 ≤ hit {i,j} s := by unfold hit; split <;> norm_num
  have all := Finset.sum_nonneg (s:=bad i) (fun j _ => pos j)
  by_cases present : i ∈ s
  · by_cases ok : Disjoint s (bad i)
    · simp [hit,flag,clean,present,ok]
    · obtain ⟨j,js,jb⟩ := Finset.not_disjoint_iff.mp ok
      have h := Finset.single_le_sum (s:=bad i) (fun j _ => pos j) jb
      have one : hit {i,j} s=1 := if_pos (Finset.insert_subset present (Finset.singleton_subset_iff.mpr js))
      rw [one] at h
      simpa [hit,flag,clean,present,ok] using h
  · have zero := flag_nonneg (clean bad i s)
    simpa [hit,present] using add_nonneg zero all

/-- A branchwise Bonferroni bound for a law with the raw independent
moments. The erasure event itself can be a nonlinear conflict filter. -/
theorem branch_erasure (F I : Finset X) (inF : I ⊆ F) (bad : X → Finset X)
    (L : Law (Finset X)) (valid : IsLaw L) (p : X → ℚ) (base : ℚ) (hb : 0 ≤ base)
    (D : ℕ) (small : 4*D*base ≤ 1/2)
    (range : ∀ i ∈ F, 0 ≤ p i ∧ p i ≤ 2*base) (lower : ∀ i ∈ I, base ≤ p i)
    (blockSet : ∀ i ∈ I, bad i ⊆ F ∧ i ∉ bad i ∧ (bad i).card ≤ D)
    (blocks : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → j ∈ bad i)
    (mom : ∀ H ⊆ F, H.card ≤ 4 → mean L (hit H)=∏ j ∈ H, p j)
    (erase : Finset X → Prop) (sufficient : ∀ s i, i ∈ I → clean bad i s → erase s) :
    I.card*base/2 ≤ mean L (fun s => flag (erase s)) := by
  have term i (hi : i ∈ I) : base/2 ≤ mean L (fun s => flag (clean bad i s)) := by
    obtain ⟨sub,missing,size⟩ := blockSet i hi
    have singleton : mean L (hit {i})=p i := by
      simpa using mom {i} (Finset.singleton_subset_iff.mpr (inF hi)) (by simp)
    have pair j (hj : j ∈ bad i) : mean L (hit {i,j}) ≤ 4*base^2 := by
      have ne : i ≠ j := by intro eq; exact missing (eq ▸ hj)
      have bound := mom {i,j} (Finset.insert_subset (inF hi) (Finset.singleton_subset_iff.mpr (sub hj))) (by simp [ne])
      simp [ne] at bound
      rw [bound]
      have h := mul_le_mul (range i (inF hi)).2 (range j (sub hj)).2 (range j (sub hj)).1 (by positivity)
      nlinarith only [h]
    have sum := Finset.sum_le_sum pair
    simp only [Finset.sum_const,nsmul_eq_mul] at sum
    have h := mean_mono L valid (fun s => losses i bad s)
    rw [mean_add,mean_sum,singleton] at h
    have n : ((bad i).card:ℚ) ≤ D := by exact_mod_cast size
    have coarse := mul_le_mul_of_nonneg_right n (by positivity : 0 ≤ 4*base^2)
    nlinarith only [sum,h,coarse,lower i hi,mul_le_mul_of_nonneg_right small hb]
  have low := Finset.sum_le_sum term
  simp only [Finset.sum_const,nsmul_eq_mul] at low
  have often := mean_mono L valid (clean_count I bad erase blocks sufficient)
  rw [mean_sum] at often
  linarith only [low,often]

def incoming (F : Finset X) (out : X → Finset Y) (j : Y) := F.filter (fun i => j ∈ out i)

def conflicts (F : Finset X) (out : X → Finset Y) (i : X) :=
  (F.erase i).filter (fun h => ¬ Disjoint (out i) (out h))

/-- The actual conflict neighbourhood is bounded using the graph's
in-degrees and the outgoing cardinality of a balanced source. -/
theorem conflict_spec (F : Finset X) (out : X → Finset Y) (i : X) (Δ : ℕ)
    (outdegree : (out i).card ≤ Δ) (indegree : ∀ j ∈ out i, (incoming F out j).card ≤ Δ) :
    conflicts F out i ⊆ F ∧ i ∉ conflicts F out i ∧ (conflicts F out i).card ≤ Δ^2 := by
  have sub : conflicts F out i ⊆ (out i).biUnion (incoming F out) := by
    intro h hh
    obtain ⟨m,ovr⟩ := Finset.mem_filter.mp hh
    obtain ⟨j,ji,jh⟩ := Finset.not_disjoint_iff.mp ovr
    exact Finset.mem_biUnion.mpr ⟨j,ji,Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp m).2,jh⟩⟩
  have count := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have sum := Finset.sum_le_sum indegree
  simp only [Finset.sum_const,smul_eq_mul] at sum
  exact ⟨fun _ h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2,
    fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl,
    by rw [pow_two]; exact (count.trans sum).trans (Nat.mul_le_mul_right _ outdegree)⟩

/-- Fair mixing of the balanced filtered branch and the unbalanced direct
triggers yields the manuscript's ℓ/2 erasure probability for a target.
The branch laws may have only polynomially many atoms. -/
theorem fair_target_survival (F : Finset X) (out : X → Finset Y) (j : Y)
    (U : Finset Z) (fires : Finset Z) (uF : fires ⊆ U) (balanced : Law (Finset X))
    (unbalanced : Law (Finset Z)) (pb : X → ℚ) (pu : Z → ℚ) (Δ : ℕ) (ℓ : ℚ)
    (hΔ : 0 < Δ) (hℓ : 0 ≤ ℓ)
    (count : (incoming F out j).card+fires.card=Δ)
    (degree : ∀ i ∈ incoming F out j, (out i).card ≤ Δ ∧ ∀ t ∈ out i, (incoming F out t).card ≤ Δ)
    (vb : IsLaw balanced) (vu : IsLaw unbalanced)
    (base : ℚ) (clock : base*Δ=2*ℓ) (small : 4*(Δ:ℚ)^2*base ≤ 1/2)
    (brange : ∀ i ∈ F, 0 ≤ pb i ∧ pb i ≤ 2*base)
    (urange : ∀ i ∈ U, 0 ≤ pu i ∧ pu i ≤ 2*base)
    (blow : ∀ i ∈ incoming F out j, base ≤ pb i) (ulow : ∀ i ∈ fires, base ≤ pu i)
    (bm : ∀ H ⊆ F, H.card ≤ 4 → mean balanced (hit H)=∏ i ∈ H, pb i)
    (um : ∀ H ⊆ U, H.card ≤ 4 → mean unbalanced (hit H)=∏ i ∈ H, pu i) :
    ℓ/2 ≤ (mean balanced (fun s => flag (∃ i ∈ incoming F out j, clean (conflicts F out) i s))+
      mean unbalanced (fun s => flag (∃ i ∈ fires, i ∈ s)))/2 := by
  have dpos : 0 < (Δ:ℚ) := by exact_mod_cast hΔ
  have bprod : 0 ≤ base*(Δ:ℚ) := by rw [clock]; positivity
  have bpos : 0 ≤ base := nonneg_of_mul_nonneg_left bprod dpos
  have step : 4*((Δ^2:ℕ):ℚ)*base ≤ 1/2 := by exact_mod_cast small
  have cap := branch_erasure F (incoming F out j) (Finset.filter_subset _ _) (conflicts F out) balanced vb
    pb base bpos (Δ^2) step brange blow (fun i hi => conflict_spec F out i Δ (degree i hi).1 (degree i hi).2)
    (by
      intro i hi h hh ne
      obtain ⟨hF,jh⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,hF⟩,
        Finset.not_disjoint_iff.mpr ⟨j,(Finset.mem_filter.mp hi).2,jh⟩⟩)
    bm (fun s => ∃ i ∈ incoming F out j, clean (conflicts F out) i s) (fun _ i hi clean => ⟨i,hi,clean⟩)
  have fsize : fires.card ≤ Δ^2 := by
    have le : fires.card ≤ Δ := by omega
    exact le.trans (by nlinarith only [Nat.mul_le_mul_left Δ (show 1 ≤ Δ by omega)])
  have other := branch_erasure U fires uF (fun i => fires.erase i) unbalanced vu pu base bpos (Δ^2) step
    urange ulow (fun i _ => ⟨Finset.Subset.trans (Finset.erase_subset _ _) uF,Finset.notMem_erase _ _,
      (Finset.card_erase_le (s:=fires) (a:=i)).trans fsize⟩)
    (fun _ _ _ mem ne => Finset.mem_erase.mpr ⟨ne,mem⟩) um (fun s => ∃ i ∈ fires, i ∈ s) (fun _ i hi clean => ⟨i,hi,clean.1⟩)
  have cast : ((incoming F out j).card:ℚ)+fires.card=Δ := by exact_mod_cast count
  nlinarith only [cap,other,clock,congrArg (fun x : ℚ => base*x) cast]

#print axioms conflict_spec
#print axioms fair_target_survival
end
end KMeansRounding
