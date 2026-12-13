import Bundles
namespace KMeansConcreteBundles
variable {ι κ : Type*} [LinearOrder κ]
theorem bundle_test (S : Finset κ) (d : κ → κ → ℚ) (U : κ → Finset ι) (D : κ → ι → ℚ)
    (δ : ℚ) (hδ : 0 ≤ δ) (s : κ) (p : ι) :
    p ∈ bundle S d U D δ s ↔ p ∈ U s ∧ ∀ t ∈ S, t ≠ s → D s p ≤ δ*d s t := by
  by_cases hn : (S.erase s).Nonempty
  · simp only [bundle, hn, ↓reduceIte, Finset.mem_filter]
    refine and_congr_right (fun _ => ⟨?_,?_⟩)
    · intro bound t ht ne
      exact bound.trans (mul_le_mul_of_nonneg_left ((closest S d s hn).2 t ht ne) hδ)
    · intro all
      obtain ⟨t,mt,ne,eq⟩ := (closest S d s hn).1
      simpa only [←eq] using all t mt ne
  · simp only [bundle, hn, ↓reduceIte]
    exact ⟨fun hp => ⟨hp,fun t ht ne => (hn ⟨t,Finset.mem_erase.mpr ⟨ne,ht⟩⟩).elim⟩,And.left⟩
end KMeansConcreteBundles
