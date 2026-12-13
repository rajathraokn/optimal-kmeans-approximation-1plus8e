import PivotSampling

/-! The finite rational matrix required by OpenAI's SparseGraph.law_spec,
with its provider index first and target index second. -/
namespace KMeansPhysicalCopies
open KMeansRounding
variable {F : Type*} {Δ n : ℕ} [DecidableEq F] [LinearOrder (Copy F Δ)]

def sparseGraphInput (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ)
    (e : Fin n ≃ ↥A) (h i : Fin n) : ℚ :=
  (pivotNode A geom clock (e i).val).2 (e h).val

theorem sparseGraphInput_spec (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ)
    (mass : Δ ≤ A.card) (e : Fin n ≃ ↥A) :
    (∀ h i, 0 ≤ sparseGraphInput A geom clock e h i ∧ sparseGraphInput A geom clock e h i ≤ 1) ∧
    (∀ i, (∑ h, sparseGraphInput A geom clock e h i) = (Δ : ℚ)) ∧
    (∀ h i, (e h).val ∈ own A (e i).val → sparseGraphInput A geom clock e h i = 1) := by
  refine ⟨fun h i => ((pivotNode_spec A geom clock mass (e i).val).2.2.2 _ (e h).property).1, ?_, ?_⟩
  · intro i
    calc
      _ = ∑ h : ↥A, (pivotNode A geom clock (e i).val).2 h.val :=
        e.sum_comp (fun h : ↥A => (pivotNode A geom clock (e i).val).2 h.val)
      _ = ∑ h ∈ A, (pivotNode A geom clock (e i).val).2 h := by rw [Finset.sum_coe_sort]
      _ = _ := (pivotNode_spec A geom clock mass (e i).val).2.1
  · intro h i hh
    exact (pivotNode_spec A geom clock mass (e i).val).2.2.1 _ hh

/-- The project indexes each directed edge by target, then provider. -/
def physicalEdges {A : Finset (Copy F Δ)} (e : Fin n ≃ ↥A) (g : Fin n → Finset (Fin n)) :
    Graph F Δ :=
  Finset.univ.biUnion fun i => (g i).image fun h => ((e i).val, (e h).val)

omit [LinearOrder (Copy F Δ)] in
theorem physicalEdges_mem {A : Finset (Copy F Δ)} (e : Fin n ≃ ↥A)
    (g : Fin n → Finset (Fin n)) (i h : Fin n) :
    ((e i).val, (e h).val) ∈ physicalEdges e g ↔ h ∈ g i := by
  constructor
  · intro hm
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨k, hk, eq⟩ := Finset.mem_image.mp hj
    have hji : j = i := e.injective (Subtype.ext (congrArg Prod.fst eq))
    have hkh : k = h := e.injective (Subtype.ext (congrArg Prod.snd eq))
    simpa [hji, hkh] using hk
  · intro hh
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩

omit [LinearOrder (Copy F Δ)] in
theorem physicalEdges_inbound {A : Finset (Copy F Δ)} (e : Fin n ≃ ↥A)
    (g : Fin n → Finset (Fin n)) (i : Fin n) :
    inbound A (physicalEdges e g) (e i).val = (g i).map
      (e.toEmbedding.trans (⟨Subtype.val, Subtype.val_injective⟩ : ↥A ↪ Copy F Δ)) := by
  ext x
  simp only [inbound, Finset.mem_filter]
  constructor
  · intro hx
    obtain ⟨ha, he⟩ := hx
    let h := e.symm ⟨x, ha⟩
    have eq : (e h).val = x := congrArg Subtype.val (e.apply_symm_apply _)
    exact Finset.mem_map.mpr ⟨h, (physicalEdges_mem e g i h).mp (eq ▸ he), eq⟩
  · intro hx
    obtain ⟨h, hg, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨(e h).property, (physicalEdges_mem e g i h).mpr hg⟩

/-- Only the degree and mandatory-edge clauses of OpenAI's graph law are
needed to obtain the per-state admissibility condition of the k-means sampler. -/
theorem physicalEdges_admissible (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ)
    (mass : Δ ≤ A.card) (e : Fin n ≃ ↥A) (g : Fin n → Finset (Fin n))
    (degree : ∀ i, (g i).card = Δ)
    (forced : ∀ h i, sparseGraphInput A geom clock e h i = 1 → h ∈ g i) :
    admissible A (physicalEdges e g) := by
  intro x hx
  obtain ⟨i, ei⟩ := e.surjective (⟨x,hx⟩ : ↥A)
  have ex : (e i).val = x := congrArg Subtype.val ei
  rw [← ex, physicalEdges_inbound]
  refine ⟨(Finset.card_map _).trans (degree i), ?_⟩
  intro y hy
  have ha : y ∈ A := by
    have hp := hy
    simp only [own, Finset.mem_inter] at hp
    exact hp.1
  obtain ⟨h, eh⟩ := e.surjective (⟨y,ha⟩ : ↥A)
  have ey : (e h).val = y := congrArg Subtype.val eh
  exact Finset.mem_map.mpr ⟨h, forced h i ((sparseGraphInput_spec A geom clock mass e).2.2 h i
    (ey ▸ hy)), ey⟩

open KMeansSupport

/-- Preserve the order and weights of the supplied sparse distribution. -/
def physicalEdgeLaw {A : Finset (Copy F Δ)} (e : Fin n ≃ ↥A)
    (L : Law (Fin n → Finset (Fin n))) : Law (Graph F Δ) :=
  L.map (fun x => (x.1, physicalEdges e x.2))

omit [LinearOrder (Copy F Δ)] in
theorem physicalEdgeLaw_single {A : Finset (Copy F Δ)} (e : Fin n ≃ ↥A)
    (L : Law (Fin n → Finset (Fin n))) (i h : Fin n) :
    mean (physicalEdgeLaw e L) (hit {((e i).val, (e h).val)}) =
      mean L (fun g => if h ∈ g i then 1 else 0) := by
  simp only [mean, physicalEdgeLaw, List.map_map, Function.comp_def, hit,
    Finset.singleton_subset_iff, physicalEdges_mem]

omit [LinearOrder (Copy F Δ)] in
theorem physicalEdgeLaw_pair {A : Finset (Copy F Δ)} (e : Fin n ≃ ↥A)
    (L : Law (Fin n → Finset (Fin n))) (i j h k : Fin n) :
    mean (physicalEdgeLaw e L) (hit {((e i).val, (e h).val), ((e j).val, (e k).val)}) =
      mean L (fun g => (if h ∈ g i then 1 else 0) * (if k ∈ g j then 1 else 0)) := by
  simp only [mean, physicalEdgeLaw, List.map_map, Function.comp_def, hit,
    Finset.insert_subset_iff, Finset.singleton_subset_iff, physicalEdges_mem]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases hh : h ∈ a.2 i <;> by_cases hk : k ∈ a.2 j <;> simp [hh, hk]

/-- OpenAI counts single-edge and edge-pair features separately. Its bound
fits the support cap used by the physical k-means analysis. -/
theorem sparseGraph_size_fits (N : ℕ) :
    N + N*N + 1 ≤ (1+N)^2 + 1 := by nlinarith

omit [LinearOrder (Copy F Δ)] in
theorem physicalEdgeLaw_isLaw {A : Finset (Copy F Δ)} (e : Fin n ≃ ↥A)
    (L : Law (Fin n → Finset (Fin n))) (h : IsLaw L) : IsLaw (physicalEdgeLaw e L) := by
  constructor
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact h.1 b hb
  · simpa only [physicalEdgeLaw, List.map_map, Function.comp_def] using h.2

omit [LinearOrder (Copy F Δ)] in
theorem physicalEdges_subset {A : Finset (Copy F Δ)} (e : Fin n ≃ ↥A)
    (g : Fin n → Finset (Fin n)) : physicalEdges e g ⊆ A ×ˢ A := by
  intro z hz
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_product.mpr ⟨(e i).property, (e h).property⟩

theorem physicalEdges_positive (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ)
    (mass : Δ ≤ A.card) (e : Fin n ≃ ↥A) (g : Fin n → Finset (Fin n))
    (forbid : ∀ h i, sparseGraphInput A geom clock e h i = 0 → h ∉ g i)
    (i h : Fin n) (edge : ((e i).val, (e h).val) ∈ physicalEdges e g) :
    0 < sparseGraphInput A geom clock e h i :=
  lt_of_le_of_ne ((sparseGraphInput_spec A geom clock mass e).1 h i).1
    (fun hz => forbid h i hz.symm ((physicalEdges_mem e g i h).mp edge))

#print axioms sparseGraphInput_spec
#print axioms physicalEdges_admissible
#print axioms physicalEdgeLaw_single
#print axioms physicalEdgeLaw_pair
#print axioms physicalEdgeLaw_isLaw
#print axioms physicalEdges_positive
end KMeansPhysicalCopies
