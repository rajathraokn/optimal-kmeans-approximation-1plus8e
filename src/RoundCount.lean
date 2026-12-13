import EventVariance
import PhysicalAdaptive

namespace KMeansPhysicalCopies
open KMeansHistory KMeansCountLaw KMeansOpeningCount KMeansSupport
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} [Fintype F] {C : Type*} {Δ : ℕ}

def copyAllowance (Δ : ℕ) (b : ℚ) : ℕ := ⌈4*(Δ:ℚ)^2/b⌉₊

omit [Fintype F] in
theorem forced_allowance (A : Finset (Copy F Δ)) (G : Graph F Δ) (b : ℚ) (bp : 0<b)
    (dp : 0<Δ) (deg : ∀ i ∈ A, (inbound A G i).card=Δ) :
    Δ*(heavy A G (heavyThreshold b A G)).card ≤ copyAllowance Δ b := by
  have H := heavy_sites_bound A G dp deg b bp
  have le : (Δ:ℚ)*(heavy A G (heavyThreshold b A G)).card ≤ 4*(Δ:ℚ)^2/b :=
    (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)).trans_eq (by ring)
  apply (Nat.cast_le (α:=ℚ)).mp
  rw [Nat.cast_mul]
  exact le.trans (Nat.le_ceil _)

omit [Fintype F] in
theorem small_allowance (A : Finset (Copy F Δ)) (G : Graph F Δ) (b : ℚ) (bp : 0<b)
    (dp : 0<Δ) (deg : ∀ i ∈ A, (inbound A G i).card=Δ) (small : b*imbalance A G≤1) :
    Δ*(A \ balanced A G).card ≤ copyAllowance Δ b := by
  have bound := mul_le_mul_of_nonneg_left (unbalanced_sources A G dp deg) (Nat.cast_nonneg (α:=ℚ) Δ)
  have pay : (Δ:ℚ)*(A \ balanced A G).card ≤ 4*(Δ:ℚ)^2/b := by
    apply (le_div_iff₀ bp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right bound bp.le,
      mul_le_mul_of_nonneg_right small (sq_nonneg (Δ:ℚ)),sq_nonneg (Δ:ℚ)]
  apply (Nat.cast_le (α:=ℚ)).mp
  rw [Nat.cast_mul]
  exact pay.trans (Nat.le_ceil _)

omit [Fintype F] in
theorem unbalanced_deterministic (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ)
    (B1 : 1≤B) (raw : Finset (Action F Δ)) :
    (update A G B (.inr raw)).card ≤ A.card+Δ*(A \ balanced A G).card := by
  let U := A \ balanced A G
  let R := resetUnbalanced A G B raw
  have sub : R ⊆ U.image Prod.fst := by
    intro x hx
    rcases Finset.mem_union.mp hx with forced | chosen
    · obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp forced
      obtain ⟨ha,gt⟩ := Finset.mem_filter.mp hh
      apply Finset.mem_image_of_mem
      refine Finset.mem_sdiff.mpr ⟨ha,?_⟩
      intro yes
      have eq := (Finset.mem_filter.mp yes).2
      rw [eq] at gt
      nlinarith only [gt,mul_le_mul_of_nonneg_right B1 (Nat.cast_nonneg (α:=ℚ) Δ)]
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp chosen
      obtain ⟨h,hh,mem⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp he).2
      have eq := emitted_src A G B h e mem
      exact Finset.mem_image_of_mem _ (eq ▸ hh)
  have nR : R.card ≤ U.card := (Finset.card_le_card sub).trans Finset.card_image_le
  have pay := (reset_slots (Δ:=Δ) R).trans (Nat.mul_le_mul_right Δ nR)
  have keep : (A \ eraseUnbalanced A G B raw).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
  change ((A \ eraseUnbalanced A G B raw) ∪ R.biUnion (slots Δ)).card ≤ _
  rw [Nat.mul_comm Δ]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add keep pay)

omit [Fintype F] in
theorem unbalanced_flag (A : Finset (Copy F Δ)) (G : Graph F Δ) (b : ℚ) (bp : 0<b)
    (dp : 0<Δ) (deg : ∀ i ∈ A, (inbound A G i).card=Δ) (raw : Finset (Action F Δ)) :
    let B := heavyThreshold b A G
    let U := unbalanced A G B
    let Z := score unitCharge (chunkMass A G) (overlap (1/(Δ:ℝ)) (chunk A G))
    A.card+copyAllowance Δ b < (update A G B (.inr raw)).card → 0<Z (U ∩ raw) := by
  let B := heavyThreshold b A G
  let H := heavy A G B
  let U := unbalanced A G B
  let N := (update A G B (.inr raw)).card
  let K := copyAllowance Δ b
  dsimp only
  intro inc
  have bound := unbalanced_mass A G dp B raw
  have form e : (1/(Δ:ℝ))*((chunk A G e).card:ℝ) = chunkMass A G e := by
    simp [chunkMass,div_eq_inv_mul]
  change (1/(Δ:ℝ))*N-(1/(Δ:ℝ))*A.card ≤ H.card+
    score unitCharge (fun e => (1/(Δ:ℝ))*((chunk A G e).card:ℝ)) (overlap (1/(Δ:ℝ)) (chunk A G)) (raw ∩ U) at bound
  rw [funext form,Finset.inter_comm raw U] at bound
  have Q : (A.card:ℝ)+K < N := by exact_mod_cast inc
  have f : (Δ:ℝ)*H.card ≤ K := by exact_mod_cast forced_allowance A G b bp dp deg
  have dn : (0:ℝ)<Δ := by exact_mod_cast dp
  have ovr : (H.card:ℝ) < (1/(Δ:ℝ))*N-(1/(Δ:ℝ))*A.card := by
    have low : (Δ:ℝ)*H.card < (N:ℝ)-A.card := by linarith
    rw [← mul_sub,one_div,inv_mul_eq_div,lt_div_iff₀ dn,mul_comm]
    exact low
  change (1/(Δ:ℝ))*N-(1/(Δ:ℝ))*A.card ≤ H.card+_ at bound
  change 0<score _ _ _ (U ∩ raw)
  linarith only [ovr,bound]

#print axioms forced_allowance
#print axioms unbalanced_flag
end
end KMeansPhysicalCopies
