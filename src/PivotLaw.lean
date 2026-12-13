import PivotCompression
import FiniteSupport

namespace KMeansPivot
open KMeansSupport
open scoped BigOperators

private theorem index_sum (L : List X) (f : X → ℚ) :
    (∑ i : Fin L.length, f (L.get i)) = (L.map f).sum := by
  rw [← List.sum_ofFn, ← List.ofFn_get L] at *
  simp

private theorem sorted_sum [LinearOrder ι] (S : Finset ι) (f : ι → ℚ) :
    ((S.sort (· ≤ ·)).map f).sum = ∑ i ∈ S, f i := by
  rw [((Finset.sort_perm_toList S (· ≤ ·)).map f).sum_eq, Finset.sum_map_toList]

/-- Executable rational Carathéodory compression on indexed input atoms.
The extra row preserves total mass; ties in pivot selection use the input order. -/
def compressLaw (L : Law X) (features : List (X → ℚ)) (valid : IsLaw L) :
    {M : Law X // M.length ≤ features.length + 1 ∧ IsLaw M ∧
      (∀ a ∈ M, ∃ b ∈ L, b.2 = a.2) ∧ ∀ f ∈ features, mean M f = mean L f} := by
  let w (i : Fin L.length) := (L.get i).1
  let obs (f : X → ℚ) (i : Fin L.length) := f (L.get i).2
  let rows := (fun _ => (1 : ℚ)) :: features.map obs
  let Z := compress Finset.univ rows w (fun i _ => valid.1 (L.get i) (List.get_mem ..))
  let T := Z.val.support
  let u := Z.val.weight
  let pair (i : Fin L.length) := (u i, (L.get i).2)
  let M := (T.sort (· ≤ ·)).map pair
  have membership (a) (ha : a ∈ M) : ∃ i ∈ T, pair i = a := by
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp ha
    exact ⟨i, (Finset.mem_sort _).mp hi, eq⟩
  have total : (M.map Prod.fst).sum = 1 := by
    have e := Z.val.preserves (fun _ => 1) (List.mem_cons_self ..)
    rw [show (M.map Prod.fst).sum = ∑ i ∈ T, u i by simpa [M,pair,Function.comp_def] using sorted_sum T u]
    simpa only [moment,one_mul] using e.trans (by
      simp only [moment,one_mul]
      exact (index_sum L Prod.fst).trans valid.2)
  refine ⟨M, ?_, ⟨?_, total⟩, ?_, ?_⟩
  · simpa only [M,List.length_map,Finset.length_sort,rows,List.length_cons] using Z.property.1
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := membership a ha
    exact Z.val.nonnegative i hi
  · intro a ha
    obtain ⟨i,_,rfl⟩ := membership a ha
    exact ⟨L.get i, List.get_mem .., rfl⟩
  · intro f hf
    have e := Z.val.preserves (obs f) (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
    calc
      mean M f = ∑ i ∈ T, u i * obs f i := by
        simpa [mean,M,pair,obs,Function.comp_def] using sorted_sum T (fun i => u i * obs f i)
      _ = ∑ i : Fin L.length, w i * obs f i := by simpa only [moment, mul_comm] using e
      _ = mean L f := index_sum L (fun a => a.1 * f a.2)

#print axioms compressLaw
end KMeansPivot
