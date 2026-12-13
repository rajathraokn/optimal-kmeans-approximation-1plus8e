import GridOrdinalGeometry
import Bundles

namespace KMeansLP.GridGeometry
open KMeansConcreteBundles

/-- Scanning the retained ordinals in increasing order chooses the same first owner
as scanning the corresponding subset in the original metric. -/
theorem owner_scan {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (S : Finset α) (P : β → Finset ι) (i : ι) [LinearOrder ι] :
    owner (S.image e) P i =
      (S.sort.find? (fun a => decide (i ∈ P (e a)))).map e := by
  have hs : S.sort.map e = (S.image e).sort := by
    apply List.SortedLT.eq_of_mem_iff
    · rw [List.sortedLT_iff_pairwise,List.pairwise_map]
      exact S.sortedLT_sort.pairwise.imp (fun h => e.strictMono h)
    · exact (S.image e).sortedLT_sort
    · intro b
      simp only [List.mem_map,Finset.mem_sort,Finset.mem_image]
  simp only [owner,←hs,List.find?_map,Function.comp_def]

/-- An empty or singleton list encodes the outcome of the ordered owner scan. -/
theorem scan_list {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p).take 1 = (xs.find? p).toList := by
  rw [List.take_one,List.head?_filter]

end KMeansLP.GridGeometry
