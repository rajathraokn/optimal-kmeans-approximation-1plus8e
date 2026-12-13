import OpenAIActionProgram
import OpenAIGraphLayout
import PhysicalProbabilities

/-! Generate complete physical sample words directly. Marks outside the
eligible set are harmless: the physical selection rules already restrict
their arguments. The support bound is polynomial in the full slot count. -/
namespace KMeansPhysicalCopies.FullBranches
open KMeansRounding KMeansSupport Finset KMeansRuntime.Branch KMeansRuntime.Layout
open OAI.MetricKMedian Binary Binary.Automatic

def onUniv {E : Type} [Fintype E] {n : ℕ} (e : Fin n ≃ E) : Fin n ≃ ↥(univ : Finset E) :=
  e.trans ⟨fun x => ⟨x,mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩

abbrev slot (m Δ : ℕ) : Fin (m*Δ) ≃ Copy (Fin m) Δ := finProdFinEquiv.symm
abbrev optionSlot (m Δ : ℕ) : Fin (m*Δ+1) ≃ Option (Copy (Fin m) Δ) :=
  (finSuccEquiv _).trans (Equiv.optionCongr (slot m Δ))
abbrev action (m Δ : ℕ) : Fin ((m*Δ)*(m*Δ+1)) ≃ Action (Fin m) Δ :=
  finProdFinEquiv.symm.trans ((slot m Δ).prodCongr (optionSlot m Δ))

structure Input where
  m : ℕ
  Δ : ℕ
  A : Finset (Copy (Fin m) Δ)
  G : Graph (Fin m) Δ
  p : ℚ
  φ : ℚ
  p0 : 0 ≤ p
  φ0 : 0 ≤ φ
  legal : p*(1+φ) ≤ 1

theorem Input.p1 (x : Input) : x.p ≤ 1 :=
  le_trans (by nlinarith only [mul_nonneg x.p0 x.φ0] : x.p ≤ x.p*(1+x.φ)) x.legal

def Input.bal (x : Input) : ActionOutput.Candidates (Copy (Fin x.m) x.Δ) :=
  ⟨univ,_,onUniv (slot x.m x.Δ),fun _ => x.p,fun _ _ => ⟨x.p0,x.p1⟩⟩

noncomputable def Input.unbal (x : Input) : ActionOutput.Candidates (Action (Fin x.m) x.Δ) where
  S := univ
  n := _
  order := onUniv (action x.m x.Δ)
  p := triggerProb x.A x.G x.p x.φ
  range := by
    intro e _
    unfold triggerProb
    split
    · exact ⟨mul_nonneg x.p0 (by linarith [x.φ0]),x.legal⟩
    · exact ⟨x.p0,x.p1⟩

noncomputable def blaw (x : Input) := openAIActionLaw x.bal.S x.bal.order x.bal.p x.bal.range 4
noncomputable def ulaw (x : Input) := openAIActionLaw x.unbal.S x.unbal.order x.unbal.p x.unbal.range 4

theorem moments (x : Input) (B : ℚ) :
    IsLaw (blaw x) ∧ IsLaw (ulaw x) ∧
    (blaw x).length ≤ (1+x.m*x.Δ)^4+1 ∧
    (ulaw x).length ≤ (1+(x.m*x.Δ)*(x.m*x.Δ+1))^4+1 ∧
    (∀ H ⊆ balanced x.A x.G, H.card ≤ 4 → mean (blaw x) (hit H) = ∏ _i ∈ H, x.p) ∧
    (∀ H ⊆ unbalanced x.A x.G B, H.card ≤ 4 → mean (ulaw x) (hit H) =
      ∏ e ∈ H, triggerProb x.A x.G x.p x.φ e) := by
  have b := openAIActionLaw_spec x.bal.S x.bal.order x.bal.p x.bal.range 4
  have u := openAIActionLaw_spec x.unbal.S x.unbal.order x.unbal.p x.unbal.range 4
  have bc : x.bal.S.card = x.m*x.Δ := by change x.bal.S.card = x.bal.n; simpa using (Fintype.card_congr x.bal.order).symm
  have uc : x.unbal.S.card = (x.m*x.Δ)*(x.m*x.Δ+1) := by change x.unbal.S.card = x.unbal.n; simpa using (Fintype.card_congr x.unbal.order).symm
  exact ⟨b.1,u.1,bc ▸ b.2.1,uc ▸ u.2.1,fun H _ small => b.2.2 H (subset_univ H) small,
    fun H _ small => u.2.2 H (subset_univ H) small⟩

theorem selected (x : Input) (B : ℚ) (φ1 : x.φ ≤ 1)
    (degree : ∀ i ∈ x.A, (inbound x.A x.G i).card=x.Δ) :
    let L := mixBranches (blaw x) (ulaw x)
    (∀ e ∈ possible x.A x.G B,
      x.p/2-(x.Δ:ℚ)^2*x.p^2/2 ≤ mean L (fun w => flag (e ∈ chosen x.A x.G B w)) ∧
      mean L (fun w => flag (e ∈ chosen x.A x.G B w)) ≤ x.p*(1+x.φ)/2) ∧
    ∀ e f, e ≠ f → mean L (fun w => flag (e ∈ chosen x.A x.G B w ∧ f ∈ chosen x.A x.G B w)) ≤
      (5/2:ℚ)*x.p^2 := by
  obtain ⟨vb,_,_,_,mb,mu⟩ := moments x B
  exact ⟨selected_marginal x.A x.G B x.p x.φ x.p0 x.φ0 degree _ _ vb mb mu,
    selected_pair x.A x.G B x.p x.φ x.p0 x.φ0 φ1 _ _ vb mb mu⟩

theorem supportBound (x : Input) :
    (mixBranches (blaw x) (ulaw x)).length ≤ 2*((1+(x.m*x.Δ)*(x.m*x.Δ+1))^4+1) := by
  obtain ⟨_,_,bh,uh,_,_⟩ := moments x 0
  have cap : x.m*x.Δ ≤ (x.m*x.Δ)*(x.m*x.Δ+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have b : (blaw x).length ≤ (1+(x.m*x.Δ)*(x.m*x.Δ+1))^4+1 := bh.trans (by gcongr)
  simp only [mixBranches,List.length_append,List.length_map]
  omega

theorem survives (x : Input) (B ℓ : ℚ) (hΔ : 0 < x.Δ) (φ1 : x.φ ≤ 1)
    (rate : x.p*(x.Δ:ℚ) = 2*ℓ) (tick : 0 ≤ ℓ) (small : 4*(x.Δ:ℚ)^2*x.p ≤ 1/2)
    (degree : ∀ i ∈ x.A, (inbound x.A x.G i).card=x.Δ) :
    ∀ orig ⊆ x.A, ∀ i ∈ orig, mean (mixBranches (blaw x) (ulaw x))
      (fun w => flag (i ∈ remain x.A orig x.G B w)) ≤ 1-ℓ/2 := by
  obtain ⟨vb,vu,_,_,mb,mu⟩ := moments x B
  exact survival_of_proposal_moments x.A x.G B x.p x.φ ℓ hΔ x.p0 x.φ0 φ1 rate tick small degree
    _ _ vb vu mb mu

#print axioms survives
#print axioms supportBound
#print axioms moments
#print axioms selected
end KMeansPhysicalCopies.FullBranches
