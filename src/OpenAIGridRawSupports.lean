import OpenAIGridCompleteRaw
import OpenAIGridNormalizeExact
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder
local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder
local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE


variable {α : Type} {n : ℕ}

theorem supported_add {E : Finset α} {J K : RawObjective α (Fin n)}
    (hj : supported E J) (hk : supported E K) : supported E (claudeAdd J K) := by
  simp only [supported,claudeAdd,List.forall_mem_append]
  exact ⟨⟨hj.1,hk.1⟩,hj.2,hk.2⟩

theorem supported_scale {E : Finset α} {J : RawObjective α (Fin n)} (a : ℚ)
    (hj : supported E J) : supported E (claudeScale a J) := by
  simpa only [supported,claudeScale,List.forall_mem_map] using hj

theorem supported_sum {β : Type} {E : Finset α} (l : List β) (f : β → RawObjective α (Fin n))
    (hf : ∀ b, supported E (f b)) : supported E (claudeSum l f) := by
  induction l with
  | nil => simp [supported,claudeSum,claudeZero]
  | cons b l ih => exact supported_add (hf b) ih

variable [LinearOrder α]

theorem supported_near (A F : Finset α) (S : Finset (Fin n)) (units : Fin n → Finset α)
    (o : α → Option (Fin n)) (y price : α → ℚ) (g p0 L ν : ℚ) (sub : A ⊆ F) :
    supported (coordinates F S o) (nearObjective A F S units o y price g p0 L ν) := by
  simp only [supported,nearObjective,List.forall_mem_map,List.forall_mem_cons]
  refine ⟨direct_subset _ _ _ _ sub,?_,?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp he
    exact direct_subset F A S o sub p ((Finset.mem_sort _).mpr hp)
  · intro _ _ e he
    exact (Finset.mem_filter.mp he).1

theorem supported_far (F : Finset α) (S : Finset (Fin n)) (units : Fin n → Finset α)
    (o : α → Option (Fin n)) (y price : α → ℚ) (f : Id α (Fin n) → ℚ) (s : Fin n) (g p0 : ℚ) :
    supported (coordinates F S o) (farObjective F S units o y price f s g p0) := by
  simp only [supported,farObjective,List.forall_mem_map]
  constructor
  · intro e he
    exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp he)).1
  · simp

theorem supported_penalty (F : Finset α) (S : Finset (Fin n)) (units : Fin n → Finset α)
    (o : α → Option (Fin n)) (y : α → ℚ) (γ g : ℚ) :
    supported (coordinates F S o) (penaltyObjective F S units o y γ g) := by
  simp only [supported,penaltyObjective,List.forall_mem_map]
  constructor
  · simp
  · intro _ _ e he
    exact (Finset.mem_filter.mp he).1

theorem actual_supported (x : Instance) (h M δ γ T g ν : ℚ) :
    let B := x.setup h M δ
    supported (coordinates B.facilities B.reps B.owner) (actualRaw x h M δ γ T g ν) := by
  dsimp only [actualRaw]
  refine supported_add (supported_scale _ (supported_sum _ _ ?_)) (supported_scale _ (supported_penalty ..))
  intro j
  dsimp only [actualClient]
  split
  · apply supported_near
    exact fun _ hp => (Finset.mem_filter.mp hp).1
  · exact supported_far ..

#print axioms actual_supported
end
end KMeansLP.GridEncoding
