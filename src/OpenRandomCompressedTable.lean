import PivotLaw
import PivotBits
namespace KMeansPivot
open KMeansSupport
noncomputable section

/-- Binary width of every stored atom in the actual compression used to build
graph and trigger tables, given integer-scaled input weights. -/
theorem random_compressed_table (L : Law X) (fs : List (X → ℤ)) (valid : IsLaw L)
    (binary : ∀ f ∈ fs, ∀ a ∈ L, |f a.2| ≤ 1) (D b : ℕ) (pos : 0 < D) (bits : D ≤ 2^b)
    (weights : ∀ a ∈ L, ∃ z : ℤ, (z:ℚ) = (D:ℚ)*a.1) :
    let out := (compressLaw L (fs.map (fun f x => (f x:ℚ))) valid).val
    ∃ B : ℕ, 0 < B ∧ B ≤ 2^(b+2*(fs.length+1)^2) ∧
      ∀ a ∈ out, ∃ z : ℤ, (z:ℚ) = (B:ℚ)*a.1 := by
  let w (i : Fin L.length) := (L.get i).1
  let rows : List (Fin L.length → ℤ) := (fun _ => 1) :: fs.map (fun f i => f (L.get i).2)
  have nn (i : Fin L.length) (_ : i ∈ Finset.univ) : 0 ≤ w i := valid.1 _ (List.get_mem ..)
  have bin (r) (hr : r ∈ rows) (i : Fin L.length) (_ : i ∈ Finset.univ) : |r i| ≤ 1 := by
    rcases List.mem_cons.mp hr with rfl | hx
    · norm_num
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      exact binary f hf _ (List.get_mem ..)
  choose v hv using (fun i : Fin L.length => weights (L.get i) (List.get_mem ..))
  have moments (r) (_ : r ∈ rows) : ∃ z : ℤ, (z:ℚ) = (D:ℚ)*moment Finset.univ (rationalRow r) w := by
    refine ⟨∑ i, r i*v i, ?_⟩
    simp only [Int.cast_sum,Int.cast_mul,moment,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv]
    change _ = _*((r i:ℚ)*_)
    ring
  obtain ⟨B,hB,cap,scaled⟩ := compress_bit_bound Finset.univ rows bin w nn D b pos bits moments
  have cap' : B ≤ 2^(b+2*(fs.length+1)^2) := by simpa [rows] using cap
  refine ⟨B,hB,cap',?_⟩
  have roweq : ((fun _ : Fin L.length => (1:ℚ)) :: (fs.map (fun f x => (f x:ℚ))).map
      (fun f (i : Fin L.length) => f (L.get i).2)) = rows.map rationalRow := by
    simp [rows,rationalRow,Function.comp_def]
    constructor
    · funext i
      norm_num [rationalRow]
    · intro a ha
      rfl
  intro a ha
  unfold compressLaw at ha
  simp only [roweq] at ha
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp ha
  rw [←eq]
  dsimp only at hi ⊢
  rw [roweq] at hi ⊢
  exact scaled i ((Finset.mem_sort _).mp hi)

#print axioms random_compressed_table
end
end KMeansPivot
